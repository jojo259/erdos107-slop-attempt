import Alternating.Choices
import Alternating.Quad
import ES7Geometry

/-! Exact integer coordinates for the sharp example on eight triangles. -/
namespace ES79.Alternating

open ES8Geometry

private def base : List (ℤ × ℤ) :=
  [(228531,0), (149372,80431), (162755,133163), (186667,179347),
   (172879,172879), (57232,171695), (29728,198951), (9141,219395)]

private def rotate (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1-p.2)

private def coordinates : List (ℤ × ℤ) := base ++ base.map rotate ++ base.map (rotate ∘ rotate)

private def integerPoint (i : Nat) : ℤ × ℤ := coordinates[i]?.getD (0,0)

def examplePoint (i : Nat) : Point := ((integerPoint i).1, (integerPoint i).2)

private def intTurn (i j k : Nat) : ℤ :=
  let a := integerPoint i
  let b := integerPoint j
  let c := integerPoint k
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

private theorem real_turn (i j k : Nat) :
    orient (examplePoint i) (examplePoint j) (examplePoint k) = (intTurn i j k : ℝ) := by
  simp [examplePoint, orient, intTurn]

private theorem integer_injective : ∀ i j : Fin 24, integerPoint i = integerPoint j → i = j := by
  native_decide

theorem example_injective : Set.InjOn examplePoint {i | i < 24} := by
  intro i hi j hj same
  have sameFst := congrArg Prod.fst same
  have sameSnd := congrArg Prod.snd same
  change ((integerPoint i).1 : ℝ) = ((integerPoint j).1 : ℝ) at sameFst
  change ((integerPoint i).2 : ℝ) = ((integerPoint j).2 : ℝ) at sameSnd
  have equal : integerPoint i = integerPoint j := by
    apply Prod.ext
    · exact_mod_cast sameFst
    · exact_mod_cast sameSnd
  exact congrArg Fin.val (integer_injective ⟨i,hi⟩ ⟨j,hj⟩ equal)

private theorem integer_general : ∀ i j k : Fin 24, i ≠ j → i ≠ k → j ≠ k →
    intTurn i j k ≠ 0 := by native_decide

theorem example_general {i j k : Fin 24} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    orient (examplePoint i) (examplePoint j) (examplePoint k) ≠ 0 := by
  rw [real_turn]
  exact_mod_cast integer_general i j k ij ik jk

private def intCyclic (word : List Nat) : Bool :=
  (choices 3 word).all fun
    | [a,b,c] => 0 < intTurn a b c
    | _ => false

private theorem integer_alternating : ∀ i j : Fin 8, i < j →
    intCyclic (pairWord 8 i j) = true := by native_decide

theorem example_alternating (i j : Fin 8) (lt : i < j) : CyclicOn examplePoint (pairWord 8 i j) := by
  intro a b c ab bc bound
  have pass := List.all_eq_true.mp (integer_alternating i j lt) _
    (triple_of_positions (pairWord 8 i j) ab bc bound)
  rw [real_turn]
  exact_mod_cast (of_decide_eq_true pass)

private def negativeIntQuad : List Nat → Bool
  | [a,b,c,d] =>
    intTurn a b c * intTurn a b d * intTurn a c d * intTurn b c d < 0
  | _ => false

private def hasNegativeQuad (word : List Nat) : Bool := (choices 4 word).any negativeIntQuad

private theorem every_seven_checked :
    (choices 7 (List.range 24)).all hasNegativeQuad = true := by native_decide

private theorem real_odd_of_checked {a b c d : Nat} (negative : negativeIntQuad [a,b,c,d] = true) :
    quadProduct (examplePoint a) (examplePoint b) (examplePoint c) (examplePoint d) < 0 := by
  have odd : intTurn a b c * intTurn a b d * intTurn a c d * intTurn b c d < 0 :=
    of_decide_eq_true negative
  rw [quadProduct, real_turn, real_turn, real_turn, real_turn]
  exact_mod_cast odd

theorem example_has_no_heptagon :
    ¬ ES7Geometry.HasConvexHeptagon (examplePoint '' {i | i < 24}) := by
  classical
  rintro ⟨S, seven, inside, convex⟩
  let indices := (Finset.range 24).filter fun i => examplePoint i ∈ S
  have replay : indices.image examplePoint = S := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,hi,rfl⟩ := inside hx
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hx⟩, rfl⟩
  have index_in : ∀ i ∈ indices, i < 24 := fun i hi =>
    Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have index_card : indices.card = 7 := by
    rw [← seven, ← replay, Finset.card_image_of_injOn]
    intro i hi j hj
    exact example_injective (index_in i hi) (index_in j hj)
  let word := indices.sort (· ≤ ·)
  have word_sorted : word.SortedLT := Finset.sortedLT_sort _
  have list_of_seven : word ∈ choices 7 (List.range 24) := by
    apply choices_of_sorted_subset (List.sortedLT_range _) word_sorted
    · intro i hi
      exact List.mem_range.mpr (index_in i ((Finset.mem_sort (· ≤ ·)).mp hi))
    · simpa [word] using index_card
  have negative := List.all_eq_true.mp every_seven_checked word list_of_seven
  obtain ⟨quad, hquad, odd⟩ := List.any_eq_true.mp negative
  obtain ⟨a,b,c,d,rfl,ab,bc,cd,ha,hb,hc,hd⟩ := four_indices_of_mem_choices word_sorted hquad
  have incl {i : Nat} (h : i ∈ word) : i < 24 ∧ examplePoint i ∈ S := by
    simpa [word, indices] using (Finset.mem_sort (· ≤ ·)).mp h
  obtain ⟨ha', haS⟩ := incl ha
  obtain ⟨hb', hbS⟩ := incl hb
  obtain ⟨hc', hcS⟩ := incl hc
  obtain ⟨hd', hdS⟩ := incl hd
  have distinct {i j : Nat} (hi : i < 24) (hj : j < 24) (lt : i < j) :
      examplePoint i ≠ examplePoint j := fun eq => (ne_of_lt lt) (example_injective hi hj eq)
  exact not_convex_position_of_negative_quad (↑S : Set Point) haS hbS hcS hdS
    (distinct ha' hb' ab) (distinct ha' hc' (lt_trans ab bc))
    (distinct ha' hd' (lt_trans ab (lt_trans bc cd))) (distinct hb' hc' bc)
    (distinct hb' hd' (lt_trans bc cd)) (distinct hc' hd' cd)
    (real_odd_of_checked odd) convex

#print axioms example_has_no_heptagon

/-- The sharp example under the three-round labelling of its 24 vertices. -/
theorem eight_alternating_triangles_exist :
    ∃ p : Nat → Point, Set.InjOn p {i | i < 24} ∧
      (∀ i j k : Fin 24, i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0) ∧
      (∀ i j : Fin 8, i < j → CyclicOn p (pairWord 8 i j)) ∧
      ¬ ES7Geometry.HasConvexHeptagon (p '' {i | i < 24}) :=
  ⟨examplePoint, example_injective, fun _ _ _ => example_general,
    example_alternating, example_has_no_heptagon⟩

#print axioms eight_alternating_triangles_exist

end ES79.Alternating
