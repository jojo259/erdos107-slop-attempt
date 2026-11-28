import Hexagons.Geometry
import ES7ProjectiveTransfer

/-! A five-cap in the chart with a hull point at infinity gives a hexagon
through the hull point. -/
namespace ES79.Hexagons

open ES8Geometry ES8BalancedGeometry ES8Projective ES8CoordinateMaps

theorem hexagon_pullback (f : Point → Point) (S : Set Point)
    (inj : Set.InjOn f S) (hull : MapsHull f S)
    (found : HasConvexHexagon (f '' S)) : HasConvexHexagon S := by
  classical
  obtain ⟨T,card,inside,convex⟩ := found
  have preimages (q : T) : ∃ p, p ∈ S ∧ f p = q.val := inside q.property
  choose g inS image using preimages
  have g_inj : Function.Injective g := by
    intro a b equal
    apply Subtype.ext
    rw [← image a, ← image b, equal]
  let P := Finset.univ.image g
  have subset : (↑P : Set Point) ⊆ S := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact inS q
  have same : f '' (↑P : Set Point) = ↑T := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
      rw [image]
      exact a.property
    · intro hq
      refine ⟨g ⟨q,hq⟩, Finset.mem_image.mpr ⟨⟨q,hq⟩,by simp,rfl⟩, image ⟨q,hq⟩⟩
  refine ⟨P, by simp [P, Finset.card_image_of_injective _ g_inj, card], subset, ?_⟩
  apply convex_pullback f (↑P : Set Point) (inj.mono subset)
  · intro A hA p hp within
    exact hull A (hA.trans subset) p (subset hp) within
  · rwa [same]

theorem root_cap_hexagon (p : Fin 5 → Point) (positive : ∀ i, 0 < (p i).1)
    (ordered : StrictMono (fun i => (project (p i)).1))
    (caps : ∀ i j k : Fin 5, i < j → j < k →
      orient (project (p i)) (project (p j)) (project (p k)) < 0)
    (S : Set Point) (root : (0,0) ∈ S) (inside : ∀ i, p i ∈ S) : HasConvexHexagon S := by
  let q : Nat → Point := fun i => if h : 0 < i ∧ i < 6 then p ⟨i-1,by omega⟩ else (0,0)
  have at_zero : q 0 = (0,0) := by simp [q]
  have at_positive (i : Nat) (hi : 0 < i) (bound : i < 6) : q i = p ⟨i-1,by omega⟩ := by
    exact dif_pos ⟨hi,bound⟩
  refine hexagon_of_cyclic q ?_ S ?_
  · intro i j k ij jk bound
    have jPos : 0 < j := by omega
    have kPos : 0 < k := by omega
    have jBound : j < 6 := by omega
    have between : (⟨j-1,by omega⟩ : Fin 5) < ⟨k-1,by omega⟩ := by
      change j - 1 < k - 1
      omega
    by_cases iZero : i = 0
    · subst i
      rw [at_zero, at_positive j jPos jBound, at_positive k kPos bound]
      rw [ES7ProjectiveTransfer.radial_identity _ _ (ne_of_gt (positive _)) (ne_of_gt (positive _))]
      exact mul_pos (mul_pos (positive _) (positive _)) (sub_pos.mpr (ordered between))
    · have iPos : 0 < i := by omega
      have iBound : i < 6 := by omega
      rw [at_positive i iPos iBound, at_positive j jPos jBound, at_positive k kPos bound]
      have first : (⟨i-1,by omega⟩ : Fin 5) < ⟨j-1,by omega⟩ := by
        change i - 1 < j - 1
        omega
      have negative := caps _ _ _ first between
      rw [project_orient _ _ _ (ne_of_gt (positive _)) (ne_of_gt (positive _))
        (ne_of_gt (positive _))] at negative
      have denom := mul_pos (mul_pos (positive ⟨i-1,by omega⟩) (positive ⟨j-1,by omega⟩))
        (positive ⟨k-1,by omega⟩)
      have strict := (div_lt_iff₀ denom).mp negative
      linarith only [strict]
  · intro i hi
    by_cases h : 0 < i
    · rw [at_positive i h hi]
      exact inside _
    · have e : i = 0 := by omega
      rwa [e, at_zero]

end ES79.Hexagons
