import Alternating.Choices
import Alternating.Quad
import ES7Geometry

/-! Interpreting a successful parity test on increasing labels. -/
namespace ES79.Alternating

open ES8Geometry

private def listQuadProduct : List Point → ℝ
  | [a,b,c,d] => quadProduct a b c d
  | _ => 0

private theorem listQuadProduct_zero {xs : List Point} (size : xs.length ≠ 4) :
    listQuadProduct xs = 0 := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  all_goals first | rfl | exact False.elim (size rfl)

private theorem listQuadProduct_perm {xs ys : List Point} (perm : xs.Perm ys)
    (head : List Point) : listQuadProduct (head ++ xs) = listQuadProduct (head ++ ys) := by
  induction perm generalizing head with
  | nil => rfl
  | cons a h ih => simpa [List.append_assoc] using ih (head ++ [a])
  | swap a b tail =>
    by_cases size : head.length + tail.length = 2
    · rcases head with _ | ⟨x, _ | ⟨y, left⟩⟩
      · have len : tail.length = 2 := by simpa using size
        obtain ⟨c,d,rfl⟩ := List.length_eq_two.mp len
        exact quad_swap_first a b c d
      · have len : tail.length = 1 := by simp at size; omega
        rcases tail with _ | ⟨c, tail⟩
        · simp at len
        have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using len)
        subst tail
        exact quad_swap_middle x a b c
      · have zeroL : left = [] := List.length_eq_zero_iff.mp (by simp at size; omega)
        have zeroR : tail = [] := List.length_eq_zero_iff.mp (by simp at size; omega)
        subst left
        subst tail
        exact quad_swap_last x y a b
    · rw [listQuadProduct_zero (by simp; omega), listQuadProduct_zero (by simp; omega)]
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ head).trans (ih₂ head)

/-- The product of the four triple determinants depends only on the four points. -/
theorem quadProduct_of_perm {a b c d a' b' c' d' : Point}
    (perm : [a,b,c,d].Perm [a',b',c',d']) :
    quadProduct a b c d = quadProduct a' b' c' d' := by
  simpa only [List.nil_append,listQuadProduct] using listQuadProduct_perm perm []

theorem convex_image_of_positive_increasing_quads (p : Nat → Point) (word : List Nat)
    (sorted : word.SortedLT) (enough : 4 ≤ word.length)
    (distinct : ∀ i ∈ word, ∀ j ∈ word, p i = p j → i = j)
    (general : ∀ i ∈ word, ∀ j ∈ word, ∀ k ∈ word,
      i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0)
    (even : ∀ a ∈ word, ∀ b ∈ word, ∀ c ∈ word, ∀ d ∈ word,
      a < b → b < c → c < d → 0 < quadProduct (p a) (p b) (p c) (p d)) :
    ∃ S : Finset Point, S.card = word.length ∧
      (↑S : Set Point) ⊆ p '' {i | i ∈ word} ∧ ConvexPosition (↑S : Set Point) := by
  classical
  let vertices := word.toFinset.image p
  have size : vertices.card = word.length := by
    unfold vertices
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup sorted.nodup]
    intro i hi j hj
    exact distinct i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)
  refine ⟨vertices, size, ?_, convex_position_of_positive_quads vertices (by omega) ?_ ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, List.mem_toFinset.mp hi, rfl⟩
  · intro x hx y hy z hz xy xz yz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    exact general i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) k (List.mem_toFinset.mp hk)
      (ne_of_apply_ne p xy) (ne_of_apply_ne p xz) (ne_of_apply_ne p yz)
  · intro x hx y hy z hz w hw xy xz xw yz yw zw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    let raw := [a,b,c,d]
    let increasing := sortLabels raw
    have perm : increasing.Perm raw := List.mergeSort_perm _ _
    have noRepeated : raw.Nodup := by
      simp [raw, ne_of_apply_ne p xy, ne_of_apply_ne p xz, ne_of_apply_ne p xw,
        ne_of_apply_ne p yz, ne_of_apply_ne p yw, ne_of_apply_ne p zw]
    have nondecreasing : increasing.SortedLE := List.sortedLE_mergeSort
    have increasing_sorted : increasing.SortedLT :=
      nondecreasing.sortedLT_of_nodup (perm.nodup_iff.mpr noRepeated)
    have taken : increasing ∈ choices 4 word := by
      apply choices_of_sorted_subset sorted increasing_sorted
      · intro i hi
        have may := perm.mem_iff.mp hi
        simp only [raw, List.mem_cons, List.not_mem_nil, or_false] at may
        rcases may with rfl | rfl | rfl | rfl <;> exact List.mem_toFinset.mp (by assumption)
      · exact perm.length_eq
    obtain ⟨i,j,k,l,word_eq,ij,jk,kl,hi,hj,hk,hl⟩ := four_indices_of_mem_choices sorted taken
    have equality := listQuadProduct_perm (perm.map p) []
    simp [raw, word_eq, listQuadProduct] at equality
    rw [← equality]
    exact even i hi j hj k hk l hl ij jk kl

theorem heptagon_of_positive_increasing_quads (p : Nat → Point) (word : List Nat)
    (sorted : word.SortedLT) (seven : word.length = 7)
    (distinct : ∀ i ∈ word, ∀ j ∈ word, p i = p j → i = j)
    (general : ∀ i ∈ word, ∀ j ∈ word, ∀ k ∈ word,
      i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0)
    (even : ∀ a ∈ word, ∀ b ∈ word, ∀ c ∈ word, ∀ d ∈ word,
      a < b → b < c → c < d → 0 < quadProduct (p a) (p b) (p c) (p d)) :
    ES7Geometry.HasConvexHeptagon (p '' {i | i ∈ word}) := by
  obtain ⟨S, size, within, convex⟩ :=
    convex_image_of_positive_increasing_quads p word sorted (by omega) distinct general even
  exact ⟨S, size.trans seven, within, convex⟩

end ES79.Alternating
