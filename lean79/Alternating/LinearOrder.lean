import Alternating.FourColors
import Alternating.Normalize

/-! A colour containing an extreme point determines one linear order from
the four-colour restrictions. -/
namespace ES79.Alternating

private theorem sortLabels_congr {xs ys : List Nat} (perm : xs.Perm ys) :
    sortLabels xs = sortLabels ys :=
  List.Perm.eq_of_sortedLE List.sortedLE_mergeSort List.sortedLE_mergeSort
    ((List.mergeSort_perm _ _).trans (perm.trans (List.mergeSort_perm _ _).symm))

private theorem sortLabels_map {f : Nat → Nat} (increasing : StrictMono f) (xs : List Nat) :
    (sortLabels xs).map f = sortLabels (xs.map f) :=
  List.map_mergeSort (fun a _ b _ => by simp [increasing.le_iff_le])

private theorem sorted_choices {n : Nat} {xs : List Nat} (distinct : xs.Nodup)
    (bound : ∀ i ∈ xs, i < n) : sortLabels xs ∈ choices xs.length (List.range n) := by
  have perm : (sortLabels xs).Perm xs := List.mergeSort_perm _ _
  have le : (sortLabels xs).SortedLE := List.sortedLE_mergeSort
  exact choices_of_sorted_subset (List.sortedLT_range _) (le.sortedLT_of_nodup
    (perm.nodup_iff.mpr distinct)) (fun i hi => List.mem_range.mpr (bound i (perm.mem_iff.mp hi)))
    perm.length_eq

def FromRoot (middle : List Nat → Nat) (a b : Nat) : Prop :=
  a ≠ b ∧ b ≠ 0 ∧ (a = 0 ∨ middle (sortLabels [0,a,b]) = a)

private theorem swap_after_root (a b : Nat) : sortLabels [0,b,a] = sortLabels [0,a,b] :=
  sortLabels_congr (.cons 0 (.swap a b []))

private theorem fromRoot_asymm (middle : List Nat → Nat) (a b : Nat)
    (ab : FromRoot middle a b) (ba : FromRoot middle b a) : False := by
  rcases ab with ⟨different,b0,root | first⟩
  · exact ba.2.1 root
  rcases ba.2.2 with root | second
  · exact b0 root
  rw [swap_after_root a b, first] at second
  exact different second

private theorem fromRoot_total {middle : List Nat → Nat} (valid : ValidDesignation 9 middle)
    (without : ∀ s ∈ choices 3 (List.range 9), 0 ∈ s → middle s ≠ 0)
    (a b : Fin 9) (different : a ≠ b) :
    FromRoot middle a.val b.val ∨ FromRoot middle b.val a.val := by
  have ne : a.val ≠ b.val := fun eq => different (Fin.ext eq)
  by_cases a0 : a.val = 0
  · exact Or.inl ⟨ne, fun b0 => ne (a0.trans b0.symm), Or.inl a0⟩
  by_cases b0 : b.val = 0
  · exact Or.inr ⟨ne.symm, a0, Or.inl b0⟩
  let s := sortLabels [0,a.val,b.val]
  have chosen : s ∈ choices 3 (List.range 9) := sorted_choices
    (by simp [Ne.symm a0, Ne.symm b0, ne]) (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · decide
      · exact a.isLt
      · exact b.isLt)
  have hasZero : 0 ∈ s := by simp [s, sortLabels]
  have mem : middle s = 0 ∨ middle s = a.val ∨ middle s = b.val := by
    simpa [s, sortLabels] using valid s chosen
  rcases (mem.resolve_left (without s chosen hasZero)) with first | second
  · exact Or.inl ⟨ne, b0, Or.inr first⟩
  · exact Or.inr ⟨ne.symm, a0, Or.inr (by rwa [swap_after_root])⟩

private def ChainCheck (table : List Nat) (a b c : Fin 4) : Prop :=
  a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
  tableMiddle table (sortLabels [0,a.val,b.val]) ≠ 0 →
  tableMiddle table (sortLabels [0,b.val,c.val]) ≠ 0 →
  tableMiddle table (sortLabels [0,c.val,a.val]) ≠ 0 →
  tableMiddle table (sortLabels [0,a.val,b.val]) = a.val →
  tableMiddle table (sortLabels [0,b.val,c.val]) = b.val →
  tableMiddle table (sortLabels [a.val,b.val,c.val]) = b.val ∧
    tableMiddle table (sortLabels [0,c.val,a.val]) ≠ c.val

private instance chainCheckDecidable (table : List Nat) (a b c : Fin 4) :
    Decidable (ChainCheck table a b c) := by unfold ChainCheck; infer_instance

private theorem checked_chains :
    admissibleFour.all (fun table => decide (∀ a b c : Fin 4, ChainCheck table a b c)) = true := by
  native_decide

private theorem four_precedence {middle : List Nat → Nat} (valid : ValidDesignation 9 middle)
    (without : ∀ s ∈ choices 3 (List.range 9), 0 ∈ s → middle s ≠ 0)
    (four : ∀ s, (hs : s ∈ choices 4 (List.range 9)) → restrictedTable s hs middle ∈ admissibleFour)
    {a b c : Nat} (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (a0 : a ≠ 0) (ac : a ≠ c) (ab : FromRoot middle a b) (bc : FromRoot middle b c) :
    middle (sortLabels [a,b,c]) = b ∧ ¬ FromRoot middle c a := by
  let s := sortLabels [0,a,b,c]
  have hs : s ∈ choices 4 (List.range 9) := sorted_choices
    (by simp [Ne.symm a0, Ne.symm ab.2.1, Ne.symm bc.2.1, ab.1, ac, bc.1]) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega)
  let E := ColorEmbedding.selected s hs
  let table := restrictedTable s hs middle
  have present (x : Nat) (hx : x ∈ [0,a,b,c]) : x ∈ s := by simpa [s, sortLabels] using hx
  let loc (x : Nat) (hx : x ∈ s) : Fin 4 :=
    ⟨s.idxOf x, by simpa [selected_length hs] using List.idxOf_lt_length_iff.mpr hx⟩
  have pull (x : Nat) (hx : x ∈ s) : E.color (loc x hx).val = x := by
    rw [ColorEmbedding.selected_get hs (loc x hx).isLt]
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
  have zeroLoc : loc 0 (present 0 (by simp)) = 0 := by
    by_contra nonzero
    have lt : (0 : Nat) < (loc 0 (present 0 (by simp))).val := by
      exact Fin.pos_iff_ne_zero.mpr nonzero
    have impossible := E.increasing lt
    rw [pull 0 (present 0 (by simp))] at impossible
    omega
  have pull0 : E.color 0 = 0 := by simpa only [zeroLoc, Fin.val_zero] using pull 0 (present 0 (by simp))
  let i := loc a (present a (by simp))
  let j := loc b (present b (by simp))
  let k := loc c (present c (by simp))
  have pullI : E.color i.val = a := pull a (present a (by simp))
  have pullJ : E.color j.val = b := pull b (present b (by simp))
  have pullK : E.color k.val = c := pull c (present c (by simp))
  have i0 : i ≠ 0 := by intro eq; apply a0; rw [← pullI, eq]; exact pull0
  have j0 : j ≠ 0 := by intro eq; apply ab.2.1; rw [← pullJ, eq]; exact pull0
  have k0 : k ≠ 0 := by intro eq; apply bc.2.1; rw [← pullK, eq]; exact pull0
  have ij : i ≠ j := by intro eq; apply ab.1; rw [← pullI, ← pullJ, eq]
  have ik : i ≠ k := by intro eq; apply ac; rw [← pullI, ← pullK, eq]
  have jk : j ≠ k := by intro eq; apply bc.1; rw [← pullJ, ← pullK, eq]
  have liftMid (x y z : Fin 4) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      E.color (tableMiddle table (sortLabels [x.val,y.val,z.val])) =
        middle (sortLabels [E.color x.val,E.color y.val,E.color z.val]) := by
    have tmem : sortLabels [x.val,y.val,z.val] ∈ fourTriples :=
      sorted_choices (by
        simp [show x.val ≠ y.val from fun eq => xy (Fin.ext eq),
          show x.val ≠ z.val from fun eq => xz (Fin.ext eq),
          show y.val ≠ z.val from fun eq => yz (Fin.ext eq)]) (by
        intro v mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> exact Fin.isLt _)
    change E.color (tableMiddle (restrictedTable s hs middle) _) = _
    rw [table_middle_of_restriction hs tmem, (restrictedMiddle_spec valid hs tmem).2,
      sortLabels_map E.increasing]
    rfl
  have lij := liftMid 0 i j i0.symm j0.symm ij
  have ljk := liftMid 0 j k j0.symm k0.symm jk
  have lki := liftMid 0 k i k0.symm i0.symm ik.symm
  have lijk := liftMid i j k ij ik jk
  simp only [Fin.val_zero, pull0, pullI, pullJ, pullK] at lij ljk lki lijk
  have noRoot (x y : Nat) (hx : x < 9) (hy : y < 9)
      (x0 : x ≠ 0) (y0 : y ≠ 0) (xy : x ≠ y) :
      middle (sortLabels [0,x,y]) ≠ 0 := by
    apply without
    · exact sorted_choices (by simp [x0.symm, y0.symm, xy]) (by
        intro v mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> omega)
    · simp [sortLabels]
  have rule := of_decide_eq_true (List.all_eq_true.mp checked_chains table (four s hs)) i j k
  have mij : tableMiddle table (sortLabels [0,i.val,j.val]) ≠ 0 := by
    intro eq
    rw [eq, pull0] at lij
    exact noRoot a b ha hb a0 ab.2.1 ab.1 lij.symm
  have mjk : tableMiddle table (sortLabels [0,j.val,k.val]) ≠ 0 := by
    intro eq
    rw [eq, pull0] at ljk
    exact noRoot b c hb hc ab.2.1 bc.2.1 bc.1 ljk.symm
  have mki : tableMiddle table (sortLabels [0,k.val,i.val]) ≠ 0 := by
    intro eq
    rw [eq, pull0] at lki
    exact noRoot c a hc ha bc.2.1 a0 ac.symm lki.symm
  have rAB := ab.2.2.resolve_left a0
  have rBC := bc.2.2.resolve_left ab.2.1
  have ijMiddle := E.increasing.injective (lij.trans (rAB.trans pullI.symm))
  have jkMiddle := E.increasing.injective (ljk.trans (rBC.trans pullJ.symm))
  obtain ⟨median,noCycle⟩ := rule i0 j0 k0 ij ik jk mij mjk mki ijMiddle jkMiddle
  constructor
  · rw [median, pullJ] at lijk
    exact lijk.symm
  · intro ca
    have value := ca.2.2.resolve_left bc.2.1
    exact noCycle (E.increasing.injective (lki.trans (value.trans pullK.symm)))

private theorem before_from_index {middle : List Nat → Nat} {order : List Nat}
    (sorted : order.Pairwise (FromRoot middle)) {a b : Nat} (ha : a ∈ order) (hb : b ∈ order)
    (lt : order.idxOf a < order.idxOf b) : FromRoot middle a b := by
  let i : Fin order.length := ⟨order.idxOf a, List.idxOf_lt_length_iff.mpr ha⟩
  let j : Fin order.length := ⟨order.idxOf b, List.idxOf_lt_length_iff.mpr hb⟩
  have pair := sorted.rel_get_of_lt (show i < j from lt)
  change FromRoot middle (order[order.idxOf a]'i.isLt) (order[order.idxOf b]'j.isLt) at pair
  rwa [List.getElem_idxOf, List.getElem_idxOf] at pair

theorem global_order_of_designations {middle : List Nat → Nat} (valid : ValidDesignation 9 middle)
    (without : ∀ s ∈ choices 3 (List.range 9), 0 ∈ s → middle s ≠ 0)
    (four : ∀ s, (hs : s ∈ choices 4 (List.range 9)) → restrictedTable s hs middle ∈ admissibleFour) :
    ∃ tail : List Nat, tail.Perm (List.range' 1 8) ∧
      ∀ s ∈ choices 3 (List.range 9), middle s = medianIn (0 :: tail) s := by
  let before (a b : Fin 9) := FromRoot middle a.val b.val
  have acyclic (a b c : Fin 9) (ab : before a b) (bc : before b c) (ca : before c a) : False := by
    have ac : a.val ≠ c.val := by
      intro eq
      exact ca.1 eq.symm
    exact (four_precedence valid without four a.isLt b.isLt c.isLt ca.2.1 ac ab bc).2 ca
  obtain ⟨ordered, permOrdered, sortedOrdered⟩ :=
    sorted_precedence (List.finRange 9) (List.nodup_finRange 9) before (fromRoot_total valid without)
      (fun a b => fromRoot_asymm middle a.val b.val) acyclic
  let order := ordered.map Fin.val
  have labels : (List.finRange 9).map Fin.val = List.range 9 := by decide
  have perm : order.Perm (List.range 9) := by simpa only [labels] using permOrdered.map Fin.val
  have sorted : order.Pairwise (FromRoot middle) := List.pairwise_map.mpr sortedOrdered
  have headZero : ∃ tail : List Nat, order = 0 :: tail := by
    have zeroMem : 0 ∈ order := perm.mem_iff.mpr (by decide)
    cases shape : order with
    | nil => simp [shape] at zeroMem
    | cons x tail =>
      have rootOr : x = 0 ∨ 0 ∈ tail := by
        simpa [shape, eq_comm] using zeroMem
      rcases rootOr with rfl | later
      · exact ⟨tail,rfl⟩
      · rw [shape] at sorted
        exact False.elim ((List.rel_of_pairwise_cons sorted later).2.1 rfl)
  obtain ⟨tail,head⟩ := headZero
  have tailPerm : tail.Perm (List.range' 1 8) := by
    rw [head, show List.range 9 = 0 :: List.range' 1 8 from by decide] at perm
    exact perm.cons_inv
  refine ⟨tail,tailPerm,fun s hs => ?_⟩
  rw [← head]
  let compare (a b : Nat) : Bool := decide (order.idxOf a ≤ order.idxOf b)
  let ranked := s.mergeSort compare
  have rankedPerm : ranked.Perm s := List.mergeSort_perm _ _
  have rankedLength : ranked.length = 3 := rankedPerm.length_eq.trans (selected_length hs)
  have rankNondecreasing : ranked.Pairwise (fun a b => order.idxOf a ≤ order.idxOf b) := by
    have le_tr (a b c : Nat) : compare a b → compare b c → compare a c := by
      simp only [compare, decide_eq_true_eq]
      exact le_trans
    have le_tot (a b : Nat) : compare a b || compare b a := by
      simpa [compare, Bool.or_eq_true] using le_total (order.idxOf a) (order.idxOf b)
    simpa [compare] using List.pairwise_mergeSort le_tr le_tot s
  obtain ⟨a,b,c,rankedEq⟩ := List.length_eq_three.mp rankedLength
  rw [rankedEq] at rankNondecreasing
  simp [List.pairwise_cons] at rankNondecreasing
  have rankedNodup := rankedPerm.nodup_iff.mpr (selected_sorted hs).nodup
  rw [rankedEq] at rankedNodup
  have distinct : (a ≠ b ∧ a ≠ c) ∧ b ≠ c := by simpa using rankedNodup
  have subset (i : Nat) (hi : i ∈ [a,b,c]) : i ∈ s :=
    rankedPerm.mem_iff.mp (by rwa [rankedEq])
  have ordMem (i : Nat) (hi : i ∈ [a,b,c]) : i ∈ order :=
    perm.mem_iff.mpr (List.mem_range.mpr (selected_bound hs (subset i hi)))
  have before_ranked {x y : Nat} (hx : x ∈ [a,b,c]) (hy : y ∈ [a,b,c]) (ne : x ≠ y)
      (le : order.idxOf x ≤ order.idxOf y) : FromRoot middle x y :=
    before_from_index sorted (ordMem _ hx) (ordMem _ hy)
      (lt_of_le_of_ne le (fun eq => ne ((List.idxOf_inj (ordMem _ hx)).mp eq)))
  have ab := before_ranked (by simp) (by simp) distinct.1.1 rankNondecreasing.1.1
  have bc := before_ranked (by simp) (by simp) distinct.2 rankNondecreasing.2
  have cyclicOrder : sortLabels [a,b,c] = s := by
    have raw : [a,b,c].Perm s := rankedEq ▸ rankedPerm
    have p := (List.mergeSort_perm _ (· ≤ ·)).trans raw
    exact p.eq_of_sortedLE List.sortedLE_mergeSort (selected_sorted hs).sortedLE
  have median : middle (sortLabels [a,b,c]) = b := by
    by_cases a0 : a = 0
    · simpa [a0] using bc.2.2.resolve_left ab.2.1
    · exact (four_precedence valid without four (selected_bound hs (subset a (by simp)))
        (selected_bound hs (subset b (by simp))) (selected_bound hs (subset c (by simp)))
        a0 distinct.1.2 ab bc).1
  rw [cyclicOrder] at median
  exact median.trans (by change b = ranked[1]?.getD 0; simp [rankedEq])

end ES79.Alternating
