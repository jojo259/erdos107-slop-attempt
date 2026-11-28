import Alternating.LocalGeometry
import Alternating.Witnesses

/-! Restricting the three rounds to a subsequence of colors. -/
namespace ES79.Alternating

open ES8Geometry

structure ColorEmbedding (m n : Nat) where
  color : Nat → Nat
  increasing : StrictMono color
  within : ∀ i < m, color i < n

def ColorEmbedding.label {m n : Nat} (E : ColorEmbedding m n) (i : Nat) : Nat :=
  (i / m) * n + E.color (i % m)

theorem ColorEmbedding.label_mod {m n : Nat} (E : ColorEmbedding m n) (hm : 0 < m) (i : Nat) :
    E.label i % n = E.color (i % m) := by
  have bound := E.within (i % m) (Nat.mod_lt i hm)
  unfold label
  rw [Nat.add_mod, Nat.mul_comm (i / m) n, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt bound

theorem ColorEmbedding.label_div {m n : Nat} (E : ColorEmbedding m n) (hm : 0 < m) (i : Nat) :
    E.label i / n = i / m := by
  have bound := E.within (i % m) (Nat.mod_lt i hm)
  unfold label
  rw [Nat.mul_comm (i / m) n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt bound, Nat.add_zero]

theorem ColorEmbedding.label_bound {m n : Nat} (E : ColorEmbedding m n) (hm : 0 < m)
    {i : Nat} (hi : i < 3 * m) : E.label i < 3*n := by
  have row : i / m < 3 := (Nat.div_lt_iff_lt_mul hm).mpr hi
  have column := E.within (i % m) (Nat.mod_lt i hm)
  calc
    E.label i < (i / m) * n + n := Nat.add_lt_add_left column _
    _ = (i / m + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 3*n := Nat.mul_le_mul_right _ (by omega)

theorem ColorEmbedding.label_increasing {m n : Nat} (E : ColorEmbedding m n) (hm : 0 < m) :
    StrictMono E.label := by
  intro i j ij
  rcases lt_or_eq_of_le (Nat.div_le_div_right ij.le : i / m ≤ j / m) with lt | same
  · have col := E.within (i % m) (Nat.mod_lt i hm)
    calc
      E.label i < (i / m) * n + n := Nat.add_lt_add_left col _
      _ = (i / m + 1)*n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (j / m)*n := Nat.mul_le_mul_right _ (by omega)
      _ ≤ E.label j := Nat.le_add_right _ _
  · have ei := Nat.mod_add_div' i m
    have ej := Nat.mod_add_div' j m
    rw [same] at ei
    have col : i % m < j % m := by omega
    exact Nat.add_lt_add_left (E.increasing col) _ |>.trans_eq (by simp [label, same])

private theorem color_increasing_of_list {n : Nat} {colors : List Nat} (sorted : colors.SortedLT)
    (bound : ∀ x ∈ colors, x < n) :
    StrictMono (fun i => if hi : i < colors.length then colors[i] else n+(i-colors.length)) := by
  intro i j ij
  dsimp only
  split_ifs with hi hj hj
  · exact sorted.strictMono_get (show (⟨i,hi⟩ : Fin colors.length) < ⟨j,hj⟩ from ij)
  · have h := bound _ (List.getElem_mem hi)
    omega
  · omega
  · omega

def ColorEmbedding.ofList {n : Nat} (colors : List Nat) (sorted : colors.SortedLT)
    (bound : ∀ x ∈ colors, x < n) : ColorEmbedding colors.length n where
  color i := if hi : i < colors.length then colors[i] else n+(i-colors.length)
  increasing := color_increasing_of_list sorted bound
  within i hi := by simp [hi, bound _ (List.getElem_mem hi)]

theorem ColorEmbedding.ofList_get {n : Nat} {colors : List Nat} (sorted : colors.SortedLT)
    (bound : ∀ x ∈ colors, x < n) {i : Nat} (hi : i < colors.length) :
    (ColorEmbedding.ofList colors sorted bound).color i = colors[i] := by
  simp [ColorEmbedding.ofList, hi]

private theorem idxOf_injective_map {f : Nat → Nat} (inj : Function.Injective f) (key : Nat)
    (xs : List Nat) : (xs.map f).idxOf (f key) = xs.idxOf key := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    by_cases same : a = key
    · simp [same]
    · have distinct : f a ≠ f key := fun eq => same (inj eq)
      simp [same, distinct, ih]

theorem ColorEmbedding.colors_lift {m n : Nat} (E : ColorEmbedding m n) (hm : 0 < m)
    (xs : List Nat) : colorsOf n (xs.map E.label) = (colorsOf m xs).map E.color := by
  have mapped : (xs.map E.label).map (· % n) = (xs.map (· % m)).map E.color := by
    simp only [List.map_map, Function.comp_def, E.label_mod hm]
  have merged := List.map_mergeSort (l := xs.map (· % m)) (f := E.color)
    (r := fun a b => decide (a ≤ b)) (s := fun a b => decide (a ≤ b)) (by
      intro a _ b _
      simp [E.increasing.le_iff_le])
  unfold colorsOf sortLabels
  rw [mapped, ← merged, List.dedup_map_of_injective E.increasing.injective]

private theorem ColorEmbedding.positions_lift {m n : Nat} (E : ColorEmbedding m n) (hm : 0 < m)
    (colors xs : List Nat) :
    reducedPositions n (colors.map E.color) (xs.map E.label) = reducedPositions m colors xs := by
  unfold reducedPositions
  simp [List.map_map, Function.comp_def, E.label_div hm, E.label_mod hm,
    idxOf_injective_map E.increasing.injective]

theorem ColorEmbedding.negative_lift {m n : Nat} (E : ColorEmbedding m n) (hm : 0 < m)
    (localMid globalMid : List Nat → Nat) (xs : List Nat)
    (same : (colorsOf m xs).length = 3 →
      globalMid ((colorsOf m xs).map E.color) = E.color (localMid (colorsOf m xs))) :
    negativeTurn n globalMid (xs.map E.label) = negativeTurn m localMid xs := by
  unfold negativeTurn
  dsimp only
  rw [E.colors_lift hm, List.length_map]
  split
  · rw [same ‹_›, E.positions_lift hm, idxOf_injective_map E.increasing.injective]
  · rfl

theorem ColorEmbedding.general_pullback {p : Nat → Point} {m n : Nat} (E : ColorEmbedding m n)
    (hm : 0 < m) (general : GeneralOn p (3*n)) : GeneralOn (p ∘ E.label) (3*m) := by
  have inj := (E.label_increasing hm).injective
  constructor
  · intro a ha b hb equal
    exact inj (general.1 (E.label_bound hm ha) (E.label_bound hm hb) equal)
  · intro a b c ha hb hc ab ac bc
    exact general.2 _ _ _ (E.label_bound hm ha) (E.label_bound hm hb) (E.label_bound hm hc)
      (fun eq => ab (inj eq)) (fun eq => ac (inj eq)) (fun eq => bc (inj eq))

theorem ColorEmbedding.two_color_pullback {p : Nat → Point} {m n : Nat} (E : ColorEmbedding m n)
    (hm : 0 < m) (two : TwoColorPositive p n) : TwoColorPositive (p ∘ E.label) m := by
  intro a b c ab bc hc few
  have large := two _ _ _ (E.label_increasing hm ab) (E.label_increasing hm bc)
    (E.label_bound hm hc)
  apply large
  change (colorsOf n ([a,b,c].map E.label)).length ≠ 3
  rw [E.colors_lift hm, List.length_map]
  exact few

theorem ColorEmbedding.no_heptagon_pullback {p : Nat → Point} {m n : Nat}
    (E : ColorEmbedding m n) (hm : 0 < m)
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (p '' {i | i < 3*n})) :
    ¬ ES7Geometry.HasConvexHeptagon ((p ∘ E.label) '' {i | i < 3*m}) := by
  intro heptagon
  apply avoid (hasConvexHeptagon_mono ?_ heptagon)
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨E.label i, E.label_bound hm hi, rfl⟩

theorem selected_length {m n : Nat} {s : List Nat} (valid : s ∈ choices m (List.range n)) :
    s.length = m := (mem_choices.mp valid).2

theorem selected_sorted {m n : Nat} {s : List Nat} (valid : s ∈ choices m (List.range n)) :
    s.SortedLT := ((List.sortedLT_range n).pairwise.sublist (mem_choices.mp valid).1).sortedLT

theorem selected_bound {m n : Nat} {s : List Nat} (valid : s ∈ choices m (List.range n))
    {x : Nat} (mem : x ∈ s) : x < n :=
  List.mem_range.mp ((mem_choices.mp valid).1.subset mem)

def ColorEmbedding.selected {m n : Nat} (s : List Nat)
    (valid : s ∈ choices m (List.range n)) : ColorEmbedding m n where
  color := (ColorEmbedding.ofList s (selected_sorted valid) (fun _ => selected_bound valid)).color
  increasing := (ColorEmbedding.ofList s (selected_sorted valid) (fun _ => selected_bound valid)).increasing
  within i hi := (ColorEmbedding.ofList s (selected_sorted valid)
    (fun _ => selected_bound valid)).within i (by rwa [selected_length valid])

theorem ColorEmbedding.selected_get {m n : Nat} {s : List Nat}
    (valid : s ∈ choices m (List.range n)) {i : Nat} (hi : i < m) :
    (ColorEmbedding.selected s valid).color i = s[i]'(by rwa [selected_length valid]) := by
  exact ColorEmbedding.ofList_get (selected_sorted valid) (fun _ => selected_bound valid)
    (by rwa [selected_length valid])

theorem ColorEmbedding.selected_mem {m n : Nat} {s : List Nat}
    (valid : s ∈ choices m (List.range n)) {i : Nat} (hi : i < m) :
    (ColorEmbedding.selected s valid).color i ∈ s := by
  exact ColorEmbedding.selected_get valid hi ▸ List.getElem_mem _

theorem ColorEmbedding.selected_range {m n : Nat} {s : List Nat}
    (valid : s ∈ choices m (List.range n)) :
    (List.range m).map (ColorEmbedding.selected s valid).color = s := by
  apply List.ext_getElem
  · simp [selected_length valid]
  · intro i hi hi'
    have bound : i < m := by simpa using hi
    rw [List.getElem_map, List.getElem_range, ColorEmbedding.selected_get valid bound]

theorem ColorEmbedding.selected_preimage {m n : Nat} {s : List Nat}
    (valid : s ∈ choices m (List.range n)) (hm : 0 < m) (hn : 0 < n)
    {label : Nat} (bound : label < 3*n) (color : label % n ∈ s) :
    ∃ preimage < 3*m, (ColorEmbedding.selected s valid).label preimage = label := by
  let E := ColorEmbedding.selected s valid
  let j := s.idxOf (label % n)
  have col : j < m := by
    rw [← selected_length valid]
    exact List.idxOf_lt_length_iff.mpr color
  have row : label / n < 3 := (Nat.div_lt_iff_lt_mul hn).mpr bound
  use (label / n)*m + j
  constructor
  · calc
      (label / n)*m + j < (label / n + 1)*m := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ 3*m := Nat.mul_le_mul_right _ (by omega)
  · change E.label ((label / n)*m + j) = label
    unfold ColorEmbedding.label
    have division : ((label / n)*m + j) / m = label / n := by
      rw [Nat.mul_comm (label/n) m, Nat.mul_add_div hm, Nat.div_eq_of_lt col, Nat.add_zero]
    have residue : ((label / n)*m + j) % m = j := by
      rw [Nat.add_mod, Nat.mul_comm (label/n) m, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt col
    rw [division, residue, ColorEmbedding.selected_get valid col, List.getElem_idxOf]
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div' label n)

theorem colors_sorted (m : Nat) (xs : List Nat) : (colorsOf m xs).SortedLT := by
  unfold colorsOf
  have sorted : (sortLabels (xs.map (· % m))).SortedLE := List.sortedLE_mergeSort
  exact (sorted.pairwise.sublist (List.dedup_sublist _)).sortedLE.sortedLT_of_nodup (List.nodup_dedup _)

theorem colors_mem {m : Nat} {xs : List Nat} {c : Nat} :
    c ∈ colorsOf m xs ↔ ∃ x ∈ xs, x % m = c := by
  simp only [colorsOf, sortLabels, List.mem_dedup, List.mem_mergeSort, List.mem_map]

theorem colors_selected {m : Nat} (hm : 0 < m) (xs : List Nat) {k : Nat}
    (length : (colorsOf m xs).length = k) : colorsOf m xs ∈ choices k (List.range m) :=
  choices_of_sorted_subset (List.sortedLT_range _) (colors_sorted m xs) (fun _ mem => by
    obtain ⟨x,_,rfl⟩ := colors_mem.mp mem
    exact List.mem_range.mpr (Nat.mod_lt x hm)) length

theorem colors_eq_full {m : Nat} (hm : 0 < m) (xs : List Nat) (size : (colorsOf m xs).length = m) :
    colorsOf m xs = List.range m := by
  have sub := (mem_choices.mp (colors_selected hm xs size)).1
  exact sub.eq_of_length (by simpa using size)

end ES79.Alternating
