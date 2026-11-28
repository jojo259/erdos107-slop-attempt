import ES7Final
import Chains

/-! Geometric interfaces for the greedy heptagon argument. -/

namespace ES79

open ES8Geometry ES8BalancedGeometry ES8ActualRanks ES8Subset
open ES7Geometry ES7Residual ES7ProjectiveTransfer

def labelsAsFin {n : ℕ} (vertices : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun a => a.val ∈ vertices

theorem natSet_labelsAsFin {n : ℕ} {vertices : Finset ℕ} (h : vertices ⊆ Finset.range n) :
    natSet (labelsAsFin (n := n) vertices) = vertices := by
  ext a
  simp only [natSet, labelsAsFin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro ha
    exact ⟨⟨a, Finset.mem_range.mp (h ha)⟩, ha, rfl⟩

theorem card_labelsAsFin {n : ℕ} {vertices : Finset ℕ} (h : vertices ⊆ Finset.range n) :
    (labelsAsFin (n := n) vertices).card = vertices.card := by
  have card := Finset.card_image_of_injective (labelsAsFin (n := n) vertices) Fin.val_injective
  change (natSet (labelsAsFin (n := n) vertices)).card = _ at card
  rw [natSet_labelsAsFin h] at card
  exact card.symm

theorem restricted_card {n : ℕ} (c : Configuration n) (bound : RestrictedBound K)
    {vertices : Finset ℕ} (bounded : vertices ⊆ Finset.range n)
    (noFive : ¬ChainOn c.cup false 5 vertices) (noSix : ¬ChainOn c.cup true 6 vertices)
    (noHept : ¬HasConvexHeptagon (Set.range c.point)) : vertices.card ≤ K := by
  let labels : Finset (Fin n) := labelsAsFin vertices
  have labels_eq : natSet labels = vertices := natSet_labelsAsFin bounded
  rw [← card_labelsAsFin bounded]
  apply bound (restrict c labels)
  · intro h
    exact noFive (chainOn_cap.mpr (labels_eq ▸ hasCap_map c labels 5 h))
  · intro h
    exact noSix (chainOn_cup.mpr (labels_eq ▸ hasCup_map c labels 6 h))
  · exact fun h => noHept (ES7Subset.heptagon_mono _ _ (restrict_range c labels) h)

/-- The projective reduction in the upstream release applies to any asymmetric bound. -/
theorem es7_of_asymmetric_bound {K : ℕ} (bound : AsymmetricBound K)
    (S : Finset Point) (gp : ES7Final.GeneralPosition S) (size : K + 2 ≤ S.card) :
    HasConvexHeptagon (↑S : Set Point) := by
  classical
  by_contra noHept
  let points : S → Point := fun p => p.val
  have range_eq : Set.range points = (↑S : Set Point) := by ext p; simp [points]
  obtain ⟨t, injective⟩ := ES8Final.exists_separating_shear points Subtype.val_injective
  have general : ∀ i j k : S, i ≠ j → j ≠ k → i ≠ k →
      orient (ES8Final.shear t (points i)) (ES8Final.shear t (points j))
        (ES8Final.shear t (points k)) ≠ 0 := by
    intro i j k ij jk ik
    rw [ES8Final.shear_orient]
    exact gp _ i.property _ j.property _ k.property
      (fun h => ij (Subtype.ext h)) (fun h => jk (Subtype.ext h)) (fun h => ik (Subtype.ext h))
  obtain ⟨c, numbering, coordinates⟩ :=
    ES8CoordinateMaps.ordered_configuration (fun i => ES8Final.shear t (points i)) injective general
  have chart_range : Set.range c.point = ES8Final.shear t '' Set.range points := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨points (numbering i), ⟨numbering i, rfl⟩, (coordinates i).symm⟩
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨numbering.symm i, by simp [coordinates]⟩
  have chart_noHept : ¬HasConvexHeptagon (Set.range c.point) := by
    rw [chart_range]
    intro h
    apply noHept
    rw [← range_eq]
    exact heptagon_pullback _ _ (ES8Final.shear_injective t).injOn (ES8Final.shear_mapsHull t _) h
  have card_chart : S.card ≤ K + 1 := by
    have boundChart {m : ℕ} (d : Configuration m)
        (h : ¬HasConvexHeptagon (Set.range d.point)) : m ≤ K + 1 := by
      cases m with
      | zero => omega
      | succ m => exact ordered_bound bound d h
    simpa using boundChart c chart_noHept
  omega

end ES79
