import Viewpoints.RankedChart

/-! Preserving a specified vertex when a homogeneous chain is rooted. -/
namespace ES79.Viewpoints

open ES8Geometry ES79.Alternating

def HasRootedPolygon (n : Nat) (b : Point) (A : Set Point) : Prop :=
  ∃ P : Finset Point, P.card = n ∧ b ∈ P ∧ (↑P : Set Point) ⊆ insert b A ∧ ConvexPosition (↑P : Set Point)

theorem rooted_polygon_of_positive_chain {p : Nat → Point} {C : Finset Nat} {r : Nat}
    (size : 3 ≤ C.card) (fresh : r ∉ C) (inj : Set.InjOn p (↑(insert r C) : Set Nat))
    (general : ∀ a ∈ insert r C, ∀ b ∈ insert r C, ∀ c ∈ insert r C,
      a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (chain : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → 0 < orient (p a) (p b) (p c))
    (pairs : ∀ a ∈ C, ∀ b ∈ C, a < b → 0 < orient (p a) (p b) (p r)) :
    HasRootedPolygon (C.card+1) (p r) (p '' (↑C : Set Nat)) := by
  let D := insert r C
  have sizeD : D.card = C.card+1 := Finset.card_insert_of_notMem fresh
  have enough : 4 ≤ D.sort.length := by rw [Finset.length_sort,sizeD]; omega
  obtain ⟨P,card,inside,convex⟩ := convex_image_of_positive_increasing_quads p D.sort D.sortedLT_sort enough
    (fun _ ha _ hb eq => inj ((Finset.mem_sort _).mp ha) ((Finset.mem_sort _).mp hb) eq)
    (by simpa only [Finset.mem_sort] using general)
    (by simpa only [Finset.mem_sort] using ordered_quads_of_chain_with_root chain pairs)
  have cardP : P.card = C.card+1 := by simpa only [Finset.length_sort,sizeD] using card
  have covers : P ⊆ D.image p := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := inside hx
    exact Finset.mem_image_of_mem _ ((Finset.mem_sort _).mp hi)
  have equal : P = D.image p := Finset.eq_of_subset_of_card_le covers (by
    rw [Finset.card_image_of_injOn inj,sizeD,cardP])
  refine ⟨P,cardP,?_,?_,convex⟩
  · rw [equal]
    exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (covers hx)
    rcases Finset.mem_insert.mp hi with rfl | alone
    · exact Or.inl rfl
    exact Or.inr ⟨i,alone,rfl⟩

theorem rooted_polygon_of_labelled_points {p : Nat → Point} {C : Finset Nat} {r : Point}
    (size : 3 ≤ C.card) {A : Finset Point} (rootNew : r ∉ A) (within : ∀ i ∈ C, p i ∈ A)
    (inj : Set.InjOn p (↑C : Set Nat)) (general : ES8Final.GeneralPosition (insert r A))
    {j : Nat} (fresh : j ∉ C)
    (chain : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → 0 < orient (p a) (p b) (p c))
    (pairs : ∀ a ∈ C, ∀ b ∈ C, a < b → 0 < orient (p a) (p b) r) :
    HasRootedPolygon (C.card+1) r (p '' (↑C : Set Nat)) := by
  let q (i : Nat) := if i = j then r else p i
  have root : q j = r := by simp [q]
  have same {i : Nat} (hi : i ∈ C) : q i = p i := by
    simp [q,show i ≠ j from fun eq => fresh (eq ▸ hi)]
  have qInj : Set.InjOn q (↑(insert j C) : Set Nat) := by
    intro a ha b hb equal
    rcases Finset.mem_insert.mp ha with rfl | inA
    · rcases Finset.mem_insert.mp hb with rfl | inB
      · rfl
      rw [root,same inB] at equal
      exact False.elim (rootNew (equal.symm ▸ within b inB))
    rcases Finset.mem_insert.mp hb with rfl | inB
    · rw [same inA,root] at equal
      exact False.elim (rootNew (equal ▸ within a inA))
    exact inj inA inB (by simpa only [same inA,same inB] using equal)
  have point_in {i : Nat} (hi : i ∈ insert j C) : q i ∈ insert r A := by
    rcases Finset.mem_insert.mp hi with rfl | old
    · rw [root]
      exact Finset.mem_insert_self _ _
    rw [same old]
    exact Finset.mem_insert_of_mem (within i old)
  have qGeneral (a : Nat) (ha : a ∈ insert j C) (b : Nat) (hb : b ∈ insert j C)
      (c : Nat) (hc : c ∈ insert j C) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : orient (q a) (q b) (q c) ≠ 0 :=
    general _ (point_in ha) _ (point_in hb) _ (point_in hc) (fun eq => ab (qInj ha hb eq))
      (fun eq => bc (qInj hb hc eq)) (fun eq => ac (qInj ha hc eq))
  have found := rooted_polygon_of_positive_chain size fresh qInj qGeneral
    (fun a ha b hb c hc ab bc => by simpa only [same ha,same hb,same hc] using chain a ha b hb c hc ab bc)
    (fun a ha b hb ab => by simpa only [same ha,same hb,root] using pairs a ha b hb ab)
  have images : q '' (↑C : Set Nat) = p '' (↑C : Set Nat) := Set.image_congr (fun _ => same)
  simpa only [root,images] using found

theorem convex_of_full_rooted {A : Finset Point} {r : Point}
    (polygon : HasRootedPolygon (A.card+1) r (↑A : Set Point)) :
    ConvexPosition (↑(insert r A) : Set Point) := by
  classical
  obtain ⟨P,size,_,inside,convex⟩ := polygon
  have subset : P ⊆ insert r A := Finset.coe_subset.mp (by simpa only [Finset.coe_insert] using inside)
  have equal := Finset.eq_of_subset_of_card_le subset (size ▸ Finset.card_insert_le _ _)
  simpa only [equal] using convex

end ES79.Viewpoints
