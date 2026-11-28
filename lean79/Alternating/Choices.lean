import Alternating.Census
import Mathlib.Data.Finset.Sort

namespace ES79.Alternating

theorem mem_choices {k : Nat} {xs ys : List Nat} :
    ys ∈ choices k xs ↔ ys.Sublist xs ∧ ys.length = k := by
  simp only [choices, List.mem_reverse, List.mem_sublistsLen]

theorem choices_of_sorted_subset {k : Nat} {xs ys : List Nat} (hx : xs.SortedLT)
    (hy : ys.SortedLT) (subset : ∀ a ∈ ys, a ∈ xs) (size : ys.length = k) :
    ys ∈ choices k xs :=
  mem_choices.mpr ⟨List.sublist_of_subperm_of_sortedLE
    (List.subperm_of_subset hy.nodup subset) hy.sortedLE hx.sortedLE, size⟩

theorem four_indices_of_mem_choices {xs ys : List Nat} (sorted : xs.SortedLT)
    (member : ys ∈ choices 4 xs) :
    ∃ a b c d, ys = [a,b,c,d] ∧ a < b ∧ b < c ∧ c < d ∧
      a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs := by
  obtain ⟨sub, size⟩ := mem_choices.mp member
  have hp := sorted.pairwise.sublist sub
  have inside := sub.subset
  rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩ <;> simp at size
  subst tail
  simp [List.pairwise_cons] at hp
  exact ⟨a,b,c,d,rfl,hp.1.1,hp.2.1.1,hp.2.2,inside (by simp),inside (by simp),
    inside (by simp),inside (by simp)⟩

theorem triple_of_positions (xs : List Nat) {i j k : Nat} (ij : i < j) (jk : j < k)
    (hk : k < xs.length) :
    [xs[i]?.getD 0, xs[j]?.getD 0, xs[k]?.getD 0] ∈ choices 3 xs := by
  have hi : i < xs.length := by omega
  have hj : j < xs.length := by omega
  have inc : ([⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩] : List (Fin xs.length)).Pairwise (· < ·) := by
    simp [List.pairwise_cons]
    exact ⟨⟨ij, lt_trans ij jk⟩, jk⟩
  refine mem_choices.mpr ⟨?_, rfl⟩
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hk] using List.map_getElem_sublist inc

end ES79.Alternating
