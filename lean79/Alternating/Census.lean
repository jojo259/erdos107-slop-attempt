import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-! The four- and nine-colour finite arguments for alternating triangles. -/

namespace ES79.Alternating

def choices (k : Nat) (xs : List Nat) : List (List Nat) :=
  (List.sublistsLen k xs).reverse

def sortLabels (xs : List Nat) : List Nat := xs.mergeSort (· ≤ ·)

def inversionParity (a b c : Nat) : Bool :=
  (decide (b < a) ^^ decide (c < b)) ^^ decide (c < a)

def pairWord (m i j : Nat) : List Nat := [i,j,i+m,j+m,i+2*m,j+2*m]

def colorsOf (m : Nat) (vertices : List Nat) : List Nat :=
  (sortLabels (vertices.map (· % m))).dedup

/-- Positions of three chosen colours in their induced nine-vertex circular order. -/
def reducedPositions (m : Nat) (colors vertices : List Nat) : List Nat :=
  vertices.map fun v => 3 * (v / m) + colors.idxOf (v % m)

def consecutiveAt (positions : List Nat) (p : Nat) : Bool :=
  positions.contains ((p + 8) % 9) && positions.contains ((p + 1) % 9)

/-- True exactly for the three reversed consecutive turns about the designated colour. -/
def negativeTurn (m : Nat) (middle : List Nat → Nat) (vertices : List Nat) : Bool :=
  let colors := colorsOf m vertices
  if colors.length = 3 then
    let positions := reducedPositions m colors vertices
    positions.any fun p => p % 3 == colors.idxOf (middle colors) && consecutiveAt positions p
  else false

def positiveTurn (m : Nat) (middle : List Nat → Nat) (a b c : Nat) : Bool :=
  !(negativeTurn m middle (sortLabels [a,b,c]) ^^ inversionParity a b c)

/-- The parity of the four increasing triple signs in a sorted quadruple. -/
def evenQuad (m : Nat) (middle : List Nat → Nat) (quad : List Nat) : Bool :=
  !(choices 3 quad |>.foldl (fun odd triple => odd ^^ negativeTurn m middle triple) false)

def evenSeven (m : Nat) (middle : List Nat → Nat) (seven : List Nat) : Bool :=
  (choices 4 seven).all (evenQuad m middle)

def fourTriples : List (List Nat) := choices 3 (List.range 4)

def fourTables : List (List Nat) :=
  fourTriples.foldr (fun triple tables => triple.flatMap fun designated =>
    tables.map (designated :: ·)) [[]]

def tableMiddle (table colors : List Nat) : Nat := table[fourTriples.idxOf colors]?.getD 0

def admissibleFour : List (List Nat) :=
  [[0,0,2,2], [0,0,3,3], [1,0,0,1], [1,1,2,2],
   [1,1,3,3], [1,3,3,1], [2,0,0,2], [2,3,3,2]]

private def fourSurvives (table : List Nat) : Bool :=
  let middle := tableMiddle table
  !(choices 7 (List.range 12) |>.any (evenSeven 4 middle))

theorem four_tables_count : fourTables.length = 81 := by native_decide

theorem four_survivors : fourTables.filter fourSurvives = admissibleFour := by native_decide

theorem admissible_of_no_even_seven (table : List Nat) (candidate : table ∈ fourTables)
    (avoids : ∀ seven ∈ choices 7 (List.range 12), evenSeven 4 (tableMiddle table) seven = false) :
    table ∈ admissibleFour := by
  rw [← four_survivors]
  refine List.mem_filter.mpr ⟨candidate, ?_⟩
  simpa [fourSurvives, List.any_eq_false] using avoids

def medianIn (order colors : List Nat) : Nat :=
  (colors.mergeSort fun a b => order.idxOf a ≤ order.idxOf b)[1]?.getD 0

def middleTable (order : List Nat) : List Nat := fourTriples.map (medianIn order)

def fourOrders : List (List Nat) :=
  (List.range 4).permutations.filter fun order => admissibleFour.contains (middleTable order)

theorem four_orders_count : fourOrders.length = 16 := by native_decide

private theorem four_orders_cover :
    admissibleFour.all (fun table => fourOrders.any (fun order => middleTable order == table)) =
      true := by native_decide

theorem order_of_admissible_four {table : List Nat} (valid : table ∈ admissibleFour) :
    ∃ order ∈ fourOrders, middleTable order = table := by
  obtain ⟨order, candidate, relation⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp four_orders_cover table valid)
  exact ⟨order, candidate, beq_iff_eq.mp relation⟩

/-- Form the table of medians for four chosen colours in increasing cyclic order. -/
def cyclicRestriction (order colors : List Nat) : List Nat :=
  fourTriples.map fun triple =>
    colors.idxOf (medianIn order (triple.map fun i => colors[i]?.getD 0))

def fourCompatible (order : List Nat) : Bool :=
  (choices 4 (List.range 9)).all fun colors => admissibleFour.contains (cyclicRestriction order colors)

def nineOrders : List (List Nat) :=
  ((List.range' 1 8).permutations).map (0 :: ·)

def cyclicWord (m : Nat) (middle : List Nat → Nat) (vertices : List Nat) : Bool :=
  (choices 3 vertices).all fun
    | [a,b,c] => positiveTurn m middle a b c
    | _ => false

def validWitness (order vertices : List Nat) : Bool :=
  vertices.length == 7 && vertices.dedup == vertices &&
    vertices.all (· < 27) && cyclicWord 9 (medianIn order) vertices

private def numberRows (data : String) : List (List Nat) :=
  ((data.splitOn "\n").filter (· != "")).map fun line =>
    (line.splitOn " ").filterMap String.toNat?

/-- The first nine entries of each row give the containment order, the last seven a witness. -/
def nineWitnesses : List (List Nat × List Nat) :=
  (numberRows (include_str "nine-witnesses.txt")).map fun row => (row.take 9, row.drop 9)

def lookupWitness (order : List Nat) : Option (List Nat) :=
  (nineWitnesses.find? fun row => row.1 == order).map Prod.snd

def compatibleOrders : List (List Nat) := nineOrders.filter fourCompatible

private def verifyOrder (order : List Nat) : Bool :=
  (lookupWitness order).any (validWitness order)

private def auditNine : Bool :=
  compatibleOrders.length == 128 && compatibleOrders.all verifyOrder

private theorem audit_nine : auditNine = true := by native_decide

theorem nine_orders_count : nineOrders.length = 40320 := by native_decide

theorem nine_compatible_count : compatibleOrders.length = 128 := by
  have checked : (compatibleOrders.length == 128) = true ∧
      compatibleOrders.all verifyOrder = true := by
    simpa only [auditNine, Bool.and_eq_true] using audit_nine
  exact beq_iff_eq.mp checked.1

theorem nine_witnesses_verified : compatibleOrders.all verifyOrder = true := by
  have checked : (compatibleOrders.length == 128) = true ∧
      compatibleOrders.all verifyOrder = true := by
    simpa only [auditNine, Bool.and_eq_true] using audit_nine
  exact checked.2

theorem witness_of_order {tail : List Nat} (permutation : tail.Perm (List.range' 1 8))
    (compatible : fourCompatible (0 :: tail) = true) :
    ∃ vertices, lookupWitness (0 :: tail) = some vertices ∧ validWitness (0 :: tail) vertices = true := by
  have member : 0 :: tail ∈ nineOrders := by
    exact List.mem_map.mpr ⟨tail, List.mem_permutations.mpr permutation, rfl⟩
  have included : 0 :: tail ∈ compatibleOrders := List.mem_filter.mpr ⟨member, compatible⟩
  have checked := List.all_eq_true.mp nine_witnesses_verified _ included
  unfold verifyOrder at checked
  cases entry : lookupWitness (0 :: tail) with
  | none => simp [entry] at checked
  | some vertices => exact ⟨vertices, rfl, by simpa [entry] using checked⟩

#print axioms witness_of_order

end ES79.Alternating
