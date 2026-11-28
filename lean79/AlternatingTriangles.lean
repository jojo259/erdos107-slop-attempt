import Alternating.Example
import Alternating.Family
import Alternating.LinearOrder

/-! The sharp threshold for pairwise alternating triangles. -/
namespace ES79.Alternating

open ES8Geometry

private theorem compatible_of_medians {middle : List Nat → Nat} {order : List Nat}
    (agrees : ∀ s ∈ choices 3 (List.range 9), middle s = medianIn order s)
    (four : ∀ s, (hs : s ∈ choices 4 (List.range 9)) → restrictedTable s hs middle ∈ admissibleFour) :
    fourCompatible order = true := by
  apply List.all_eq_true.mpr
  intro s hs
  have same : cyclicRestriction order s = restrictedTable s hs middle := by
    unfold cyclicRestriction restrictedTable restrictedMiddle
    apply List.map_congr_left
    intro t ht
    apply congrArg s.idxOf
    let E := ColorEmbedding.selected s hs
    have lifted : t.map E.color ∈ choices 3 (List.range 9) :=
      ColorEmbedding.selected_sublist hs ht
    rw [agrees _ lifted]
    apply congrArg (medianIn order)
    apply List.map_congr_left
    intro i hi
    have isLocal : i < 4 := selected_bound ht hi
    rw [ColorEmbedding.selected_get hs isLocal]
    simp [List.getElem?_eq_getElem (show i < s.length by rwa [selected_length hs])]
  rw [same]
  exact List.contains_iff_mem.mpr (four s hs)

/-- Nine disjoint triangles with vertices in general position whose pairs are
convex, alternating hexagons have a convex heptagon among their vertices. -/
theorem nine_alternating_triangles_force_heptagon (p : Fin 9 → Triangle)
    (general : TriangleGeneral p) (alternating : ∀ a b, a ≠ b → Alternates (p a) (p b)) :
    ES7Geometry.HasConvexHeptagon (familyPoints p) := by
  by_contra avoid
  obtain ⟨q,generalQ,two,within,root,rootBound,rootColor,exposed⟩ :=
    family_normalized p general alternating
  have avoidQ : ¬ ES7Geometry.HasConvexHeptagon (q '' {i | i < 27}) :=
    fun found => avoid (hasConvexHeptagon_mono within found)
  obtain ⟨middle,valid,signs,contained⟩ := designations_of_avoidance (by decide : 0 < 9) generalQ two avoidQ
  have without : ∀ s ∈ choices 3 (List.range 9), 0 ∈ s → middle s ≠ 0 := by
    intro s hs _ equal
    obtain ⟨a,b,c,ha,hb,hc,ad,bd,cd,inside⟩ :=
      contained s hs root rootBound (rootColor.trans equal.symm)
    apply exposed
    refine convexHull_mono ?_ inside
    have belongs {i : Nat} (iBound : i < 27) (different : i % 9 ≠ root % 9) :
        q i ∈ familyPoints p \ {q root} :=
      ⟨within ⟨i,iBound,rfl⟩, fun same => different (congrArg (· % 9)
        (generalQ.1 iBound rootBound same))⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact belongs ha ad
    · exact belongs hb bd
    · exact belongs hc cd
  have four (s) (hs : s ∈ choices 4 (List.range 9)) : restrictedTable s hs middle ∈ admissibleFour :=
    restriction_admissible hs generalQ valid signs avoidQ
  obtain ⟨tail,permutation,agrees⟩ := global_order_of_designations valid without four
  have compatible := compatible_of_medians agrees four
  have orderedSigns : MatchesSigns q 9 (medianIn (0 :: tail)) := by
    intro a b c ab bc hc
    have sign := signs a b c ab bc hc
    by_cases rainbow : (colorsOf 9 [a,b,c]).length = 3
    · have designation := agrees _ (colors_selected (by decide) [a,b,c] rainbow)
      simpa [negativeTurn, rainbow, designation] using sign
    · simpa [negativeTurn, rainbow] using sign
  exact avoidQ (heptagon_of_verified_order orderedSigns permutation compatible)

#print axioms nine_alternating_triangles_force_heptagon

end ES79.Alternating
