import Hexagons.RootChart
import Hexagons.PathRules

/-! Reducing a potential seventeen-point counterexample to a projective
chart on sixteen points with no five-cap. -/
namespace ES79.Hexagons

open ES8Geometry ES8BalancedGeometry ES8Projective ES8CoordinateMaps ES8ActualRanks

theorem chart_of_hexagon_free_seventeen (input : Configuration 17)
    (noHexagon : ¬ HasConvexHexagon (Set.range input.point)) :
    ∃ chart : Configuration 16, Avoidance 16 true chart.cup := by
  let r := input.point 0
  let p (i : Fin 16) := shift r (input.point i.succ)
  have pos (i : Fin 16) : 0 < (p i).1 := by
    change 0 < (input.point i.succ).1 - (input.point 0).1
    exact sub_pos.mpr (input.xOrder (by change 0 < i.val+1; omega))
  have zero (i : Fin 16) : (0 : Fin 17) ≠ i.succ := by
    intro equal
    have eq := congrArg Fin.val equal
    simp at eq
  have rootZero : shift r r = (0,0) := by apply Prod.ext <;> simp [shift]
  have radial (i j : Fin 16) (ij : i ≠ j) : orient (0,0) (p i) (p j) ≠ 0 := by
    change orient (0,0) (shift r (input.point i.succ)) (shift r (input.point j.succ)) ≠ 0
    rw [← rootZero, shift_orient]
    exact generalPosition_any input 0 i.succ j.succ (zero i) (by simpa using ij) (zero j)
  have general (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
      orient (p i) (p j) (p k) ≠ 0 := by
    change orient (shift r (input.point i.succ)) (shift r (input.point j.succ))
      (shift r (input.point k.succ)) ≠ 0
    rw [shift_orient]
    exact generalPosition_any input _ _ _ (by simpa using ij) (by simpa using jk) (by simpa using ik)
  let S := shift r '' Set.range input.point
  have root : (0,0) ∈ S := ⟨r,⟨0,rfl⟩,rootZero⟩
  have inside (i : Fin 16) : p i ∈ S := ⟨input.point i.succ,⟨i.succ,rfl⟩,rfl⟩
  have avoids : ¬ HasConvexHexagon S := fun found =>
    noHexagon (hexagon_pullback _ _ (shift_injective r).injOn (shift_mapsHull r _) found)
  obtain ⟨chart,e,coordinates⟩ := ordered_projective_chart p pos radial general
  refine ⟨chart,⟨configuration_ordered_signs chart, ?_, ?_⟩⟩
  · intro found
    apply avoids
    exact hasHexagon_mono (Set.range_subset_iff.mpr inside)
      (chart_hexagon_pullback p pos chart e coordinates (hasNGon_hexagon chart found))
  · intro _ cap
    exact avoids (chart_cap_to_hexagon p pos chart e coordinates (Finset.Subset.rfl)
      (chainOn_cap.mpr cap) S root (fun i _ => inside (e i)))

theorem hexagon_on_seventeen_of_chart_exclusion
    (excluded : ∀ turn, ¬ Avoidance 16 true turn) (S : Finset Point) (card : S.card = 17)
    (general : ES8Final.GeneralPosition S) : HasConvexHexagon (↑S : Set Point) := by
  classical
  by_contra avoid
  let pts : S → Point := Subtype.val
  have range : Set.range pts = (↑S : Set Point) := by ext x; simp [pts]
  obtain ⟨t, injective⟩ := ES8Final.exists_separating_shear pts Subtype.val_injective
  have noThree (i j k : S) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
      orient (ES8Final.shear t (pts i)) (ES8Final.shear t (pts j))
        (ES8Final.shear t (pts k)) ≠ 0 := by
    rw [ES8Final.shear_orient]
    exact general _ i.property _ j.property _ k.property
      (fun eq => ij (Subtype.ext eq)) (fun eq => jk (Subtype.ext eq)) (fun eq => ik (Subtype.ext eq))
  have chart := ordered_configuration (fun i => ES8Final.shear t (pts i)) injective noThree
  have count : Fintype.card S = 17 := by simpa using card
  rw [count] at chart
  obtain ⟨ordered,e,coordinate⟩ := chart
  have noFound : ¬ HasConvexHexagon (Set.range ordered.point) := by
    intro found
    apply avoid
    have inside : Set.range ordered.point ⊆ ES8Final.shear t '' (↑S : Set Point) := by
      rintro x ⟨i,rfl⟩
      rw [← range]
      exact ⟨pts (e i),⟨e i,rfl⟩,(coordinate i).symm⟩
    exact hexagon_pullback _ _ (ES8Final.shear_injective t).injOn (ES8Final.shear_mapsHull t _)
      (hasHexagon_mono inside found)
  obtain ⟨counterexample, sem⟩ := chart_of_hexagon_free_seventeen ordered noFound
  exact excluded _ sem

end ES79.Hexagons
