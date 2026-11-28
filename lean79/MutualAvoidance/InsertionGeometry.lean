import MutualAvoidance.InsertionCensus
import Alternating.EvenSeven
import Alternating.Signs

/-! Real determinant semantics for the small mixed-hexagon insertion check. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating

private def compatible_pairs (p : Nat → Point) : Prop :=
  ∀ a b, a < b → b < 6 → (b < 3 ∨ 3 ≤ a) → 0 < orient (p a) (p b) (p 6)

private noncomputable def readInsertion (p : Nat → Point) (i : Fin 9) : Bool :=
  @decide _ (Classical.propDecidable (orient (p (i.val / 3)) (p (i.val % 3 + 3)) (p 6) < 0))

private theorem pair_sign (p : Nat → Point) (eligible : compatible_pairs p) {a b : Nat}
    (ab : a < b) (b6 : b < 6) (nz : orient (p a) (p b) (p 6) ≠ 0) :
    HasSign (insertionPair (readInsertion p) a b) (orient (p a) (p b) (p 6)) := by
  by_cases small : a < 3
  · by_cases cross : 3 ≤ b ∧ b < 6
    · rw [insertionPair,dif_pos small,dif_pos cross]
      have first : (crossIndex a b small cross).val / 3 = a := by unfold crossIndex; dsimp; omega
      have second : (crossIndex a b small cross).val % 3 + 3 = b := by unfold crossIndex; dsimp; omega
      unfold readInsertion
      rw [first,second]
      rcases lt_or_gt_of_ne nz with neg | pos
      · simp [neg,HasSign]
      · simp [not_lt_of_ge pos.le,HasSign,pos]
    rw [insertionPair,dif_pos small,dif_neg cross]
    exact eligible a b ab b6 (Or.inl (by omega))
  rw [insertionPair,dif_neg small]
  exact eligible a b ab b6 (Or.inr (by omega))

private theorem turn_sign (p : Nat → Point) (old : CyclicPositive 6 p) (eligible : compatible_pairs p)
    (general : ∀ a b c, a < 7 → b < 7 → c < 7 → a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    {i j k : Nat} (hi : i < 7) (hj : j < 7) (hk : k < 7) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    HasSign (insertionTurn (readInsertion p) i j k) (orient (p i) (p j) (p k)) := by
  let word := sortLabels [i,j,k]
  have perm : word.Perm [i,j,k] := List.mergeSort_perm _ _
  have inc : word.SortedLT := List.sortedLE_mergeSort.sortedLT_of_nodup
    (perm.nodup_iff.mpr (by simp [ij,ik,jk]))
  have len : word.length = 3 := perm.length_eq
  obtain ⟨a,b,c,shape⟩ := List.length_eq_three.mp len
  have abc : a < b ∧ b < c := by
    rw [shape] at inc
    have pairs := inc.pairwise
    simp [List.pairwise_cons] at pairs
    exact ⟨pairs.1.1,pairs.2⟩
  have member : c ∈ [i,j,k] := perm.mem_iff.mp (by simp [shape])
  have c7 : c < 7 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> assumption
  change sortLabels [i,j,k] = [a,b,c] at shape
  rw [det_sorted p ij ik jk,shape]
  unfold insertionTurn
  rw [shape]
  have s : HasSign (if c = 6 then insertionPair (readInsertion p) a b else false)
      (orient (p a) (p b) (p c)) := by
    by_cases end' : c = 6
    · subst c
      exact pair_sign p eligible abc.1 abc.2 (general a b 6 (by omega) (by omega) (by decide)
        (ne_of_lt abc.1) (ne_of_lt (abc.1.trans abc.2)) (ne_of_lt abc.2))
    rw [if_neg end']
    exact old a b c abc.1 abc.2 (by omega)
  change HasSign ((match [a,b,c] with | [a,b,6] => insertionPair (readInsertion p) a b | _ => false) ^^
      inversionParity i j k)
      (if inversionParity i j k then -orient (p a) (p b) (p c) else orient (p a) (p b) (p c))
  have bit : (match [a,b,c] with | [a,b,6] => insertionPair (readInsertion p) a b | _ => false) =
      if c = 6 then insertionPair (readInsertion p) a b else false := by
    split <;> rename_i h
    · simp only [List.cons.injEq,and_true] at h
      rcases h with ⟨rfl,rfl,rfl⟩
      rfl
    · have ne : c ≠ 6 := fun eq => h a b (by simp [eq])
      simp [ne]
  rw [bit]
  cases parity : inversionParity i j k
  · simpa [parity] using s
  · simpa [parity] using s.neg

private theorem actual_plucker (p : Nat → Point) (old : CyclicPositive 6 p) (eligible : compatible_pairs p)
    (general : ∀ a b c, a < 7 → b < 7 → c < 7 → a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    {i a b c d : Nat} (distinct : ([i,a,b,c,d] : List Nat).Nodup)
    (bounds : ∀ v ∈ [i,a,b,c,d], v < 7) : insertionPlucker (readInsertion p) i a b c d = true := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    not_false_eq_true,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨ia,ib,ic,id⟩,⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := distinct
  have sign {x y : Nat} (hx : x ∈ [i,a,b,c,d]) (hy : y ∈ [i,a,b,c,d]) (ix : i ≠ x) (iy : i ≠ y) (xy : x ≠ y) :=
    turn_sign p old eligible general (bounds i (by simp)) (bounds x hx) (bounds y hy) ix iy xy
  have first := (sign (by simp) (by simp) ia ib ab).mul (sign (by simp) (by simp) ic id cd)
  have middle := ((sign (by simp) (by simp) ia ic ac).mul (sign (by simp) (by simp) ib id bd)).neg
  have last := (sign (by simp) (by simp) ia id ad).mul (sign (by simp) (by simp) ib ic bc)
  let signOf := insertionTurn (readInsertion p) i
  let x := signOf a b ^^ signOf c d
  let y := !(signOf a c ^^ signOf b d)
  let z := signOf a d ^^ signOf b c
  change (!(x == y && y == z)) = true
  by_cases xy : x = y
  · by_cases yz : y = z
    · exfalso
      change HasSign x _ at first
      change HasSign y _ at middle
      change HasSign z _ at last
      rw [← xy] at middle
      rw [← yz,← xy] at last
      have zero := grassmann_plucker (p i) (p a) (p b) (p c) (p d)
      cases bit : x <;> simp [bit,HasSign] at first middle last <;>
        linarith only [zero,first,middle,last]
    · simp [yz]
  · simp [xy]

private theorem actual_consistent (p : Nat → Point) (old : CyclicPositive 6 p) (eligible : compatible_pairs p)
    (general : ∀ a b c, a < 7 → b < 7 → c < 7 → a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0) :
    insertionConsistent (readInsertion p) = true := by
  apply List.all_eq_true.mpr
  intro five selected
  apply List.all_eq_true.mpr
  intro i member
  obtain ⟨sub,len⟩ := mem_choices.mp selected
  have perm := List.perm_cons_erase member
  have size : (five.erase i).length = 4 := by have := List.length_erase_add_one member; omega
  obtain ⟨a,b,c,d,shape⟩ := List.length_eq_four.mp size
  rw [shape]
  rw [shape] at perm
  apply actual_plucker p old eligible general
  · exact perm.nodup_iff.mp ((List.nodup_range).sublist sub)
  · intro v hv
    exact List.mem_range.mp (sub.subset (perm.mem_iff.mpr hv))

private theorem triple_from_choices {word : List Nat} (selected : word ∈ choices 3 (List.range 6)) :
    ∃ a b c, word = [a,b,c] ∧ a < b ∧ b < c ∧ c < 6 := by
  obtain ⟨sub,len⟩ := mem_choices.mp selected
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp len
  have order := (List.sortedLT_range 6).pairwise.sublist sub
  simp [List.pairwise_cons] at order
  exact ⟨a,b,c,rfl,order.1.1,order.2,List.mem_range.mp (sub.subset (by simp))⟩

theorem eligible_hexagon_insertion (p : Nat → Point) (old : CyclicPositive 6 p)
    (eligible : ∀ a b, a < b → b < 6 → (b < 3 ∨ 3 ≤ a) → 0 < orient (p a) (p b) (p 6))
    (general : ∀ a b c, a < 7 → b < 7 → c < 7 → a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (inj : ∀ a b, a < 7 → b < 7 → p a = p b → a = b) :
    p 6 ∈ convexHull ℝ (p '' {i | i < 6}) ∨ ES7Geometry.HasConvexHeptagon (p '' {i | i < 7}) := by
  have signs {a b : Nat} (ab : a < b) (b6 : b < 6) := pair_sign p eligible ab b6
    (general a b 6 (by omega) (by omega) (by decide) (ne_of_lt ab) (by omega) (by omega))
  rcases insertion_dichotomy_checked (readInsertion p) (actual_consistent p old eligible general) with inside | convex
  · left
    unfold insertionInside at inside
    obtain ⟨word,sel,pattern⟩ := List.any_eq_true.mp inside
    obtain ⟨a,b,c,rfl,ab,bc,c6⟩ := triple_from_choices sel
    simp only [Bool.and_eq_true,Bool.not_eq_true_eq_eq_false] at pattern
    have first := signs ab (bc.trans c6)
    have second := signs (ab.trans bc) c6
    have third := signs bc c6
    rw [pattern.1.1] at first
    rw [pattern.1.2] at second
    rw [pattern.2] at third
    have reversed : 0 < orient (p c) (p a) (p 6) := by
      rw [orient_swap_first]
      exact neg_pos.mpr second
    apply convexHull_mono _ (mem_triangle_of_edge_signs (p a) (p b) (p c) (p 6) (old a b c ab bc c6)
      (show 0 < orient (p a) (p b) (p 6) from first).le (show 0 < orient (p b) (p c) (p 6) from third).le reversed.le)
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨a,ab.trans (bc.trans c6),rfl⟩
    · exact ⟨b,bc.trans c6,rfl⟩
    · exact ⟨c,c6,rfl⟩
  · right
    have hex (a b c d : Nat) (ab : a < b) (bc : b < c) (cd : c < d) (d7 : d < 7) :
        0 < quadProduct (p a) (p b) (p c) (p d) := by
      by_cases oldD : d < 6
      · exact mul_pos (mul_pos (mul_pos (old a b c ab bc (cd.trans oldD))
          (old a b d ab (bc.trans cd) oldD)) (old a c d (ab.trans bc) cd oldD)) (old b c d bc cd oldD)
      have dEq : d = 6 := by omega
      subst d
      have chosen : [a,b,c] ∈ choices 3 (List.range 6) := by
        apply choices_of_sorted_subset (List.sortedLT_range 6)
        · exact (show ([a,b,c] : List Nat).Pairwise (· < ·) from by simp [ab,bc,ab.trans bc]).sortedLT
        · intro x hx
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl | rfl | rfl <;> exact List.mem_range.mpr (by omega)
        · rfl
      have parity := List.all_eq_true.mp convex [a,b,c] chosen
      change (!(insertionPair (readInsertion p) a b ^^ insertionPair (readInsertion p) a c ^^
        insertionPair (readInsertion p) b c)) = true at parity
      have zero := Bool.eq_false_of_not_eq_true' parity
      have pre : HasSign false (orient (p a) (p b) (p c)) := old a b c ab bc cd
      have product := ((pre.mul (signs ab (bc.trans cd))).mul (signs (ab.trans bc) cd)).mul (signs bc cd)
      rw [Bool.false_xor,zero] at product
      exact product
    simpa only [List.mem_range] using
      heptagon_of_positive_increasing_quads p (List.range 7) (List.sortedLT_range _) rfl
        (fun a ha b hb => inj a b (List.mem_range.mp ha) (List.mem_range.mp hb))
        (fun a ha b hb c hc => general a b c (List.mem_range.mp ha) (List.mem_range.mp hb) (List.mem_range.mp hc))
        (fun a _ b _ c _ d hd ab bc cd => hex a b c d ab bc cd (List.mem_range.mp hd))

#print axioms eligible_hexagon_insertion

end ES79.MutualAvoidance
