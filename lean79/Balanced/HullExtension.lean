import Hexagons.Projective
import ES7ProjectiveTransfer

/-! The last geometric step of the balanced-cut argument. -/
namespace ES79.Balanced

open ES8Geometry ES8BalancedGeometry ES8Projective ES8ActualRanks
open ES79.Alternating

/-- In the chart rooted at the origin, a convex hexagon with that root
gives a five-cap. A larger label making a negative final chart turn
extends the cap. -/
theorem extend_rooted_hexagon (p : Fin 6 → Point) (positive : ∀ i, 0 < (p i).1)
    (ordered : StrictMono (fun i => (project (p i)).1))
    (general : ∀ i j k : Fin 6, i < j → j < k → orient (p i) (p j) (p k) ≠ 0)
    (old : ConvexPosition ({(0,0)} ∪ {q | ∃ i : Fin 6, i.val < 5 ∧ p i = q}))
    (newTurn : 0 < orient (p 3) (p 4) (p 5))
    (S : Set Point) (origin : (0,0) ∈ S) (within : ∀ i, p i ∈ S) :
    ES7Geometry.HasConvexHeptagon S := by
  let H : Set Point := {(0,0)} ∪ {q | ∃ i : Fin 6, i.val < 5 ∧ p i = q}
  have root : (0,0) ∈ H := by simp [H]
  have oldPoint (i : Fin 6) (hi : i.val < 5) : p i ∈ H := Or.inr ⟨i,hi,rfl⟩
  have notRoot (i : Fin 6) : (0,0) ≠ p i := by
    intro equal
    have same := congrArg Prod.fst equal
    exact (ne_of_gt (positive i)) same.symm
  have pointInj : Function.Injective p := fun i j equal =>
    ordered.injective (congrArg (fun q => (project q).1) equal)
  have radial (i j : Fin 6) (lt : i < j) : 0 < orient (0,0) (p i) (p j) := by
    rw [ES7ProjectiveTransfer.radial_identity _ _ (ne_of_gt (positive i)) (ne_of_gt (positive j))]
    exact mul_pos (mul_pos (positive i) (positive j)) (sub_pos.mpr (ordered lt))
  have oldTurn (i j k : Fin 6) (ij : i < j) (jk : j < k) (hk : k.val < 5) :
      0 < orient (p i) (p j) (p k) := by
    rcases lt_or_gt_of_ne (general i j k ij jk) with negative | positive
    · exfalso
      have hi : i.val < 5 := by simpa [Fin.lt_def] using
        (show i.val < k.val from lt_trans ij jk).trans hk
      have hj : j.val < 5 := (show j.val < k.val from jk).trans hk
      have bad : quadProduct (0,0) (p i) (p j) (p k) < 0 := by
        unfold quadProduct
        exact mul_neg_of_pos_of_neg
          (mul_pos (mul_pos (radial i j ij) (radial i k (lt_trans ij jk))) (radial j k jk)) negative
      exact not_convex_position_of_negative_quad H root (oldPoint i hi) (oldPoint j hj) (oldPoint k hk)
        (notRoot i) (notRoot j) (notRoot k) (fun eq => (ne_of_lt ij) (pointInj eq))
        (fun eq => (ne_of_lt (lt_trans ij jk)) (pointInj eq)) (fun eq => (ne_of_lt jk) (pointInj eq))
        bad old
    · exact positive
  have reverseTurn (i j k : Fin 6) (ccw : 0 < orient (p i) (p j) (p k)) :
      orient (project (p i)) (project (p j)) (project (p k)) < 0 := by
    rw [project_orient _ _ _ (ne_of_gt (positive i)) (ne_of_gt (positive j)) (ne_of_gt (positive k))]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ccw)
      (mul_pos (mul_pos (positive i) (positive j)) (positive k))
  let chart : Configuration 6 :=
    ⟨project ∘ p, ordered, fun i j k ij jk => by
      change orient (project (p i)) (project (p j)) (project (p k)) ≠ 0
      rw [project_orient _ _ _ (ne_of_gt (positive i)) (ne_of_gt (positive j)) (ne_of_gt (positive k))]
      exact div_ne_zero (neg_ne_zero.mpr (general i j k ij jk))
        (ne_of_gt (mul_pos (mul_pos (positive i) (positive j)) (positive k)))⟩
  have asCap (i j k : Fin 6)
      (negative : orient (project (p i)) (project (p j)) (project (p k)) < 0) :
      (colorConfig chart.cup true).Cap3 i.val j.val k.val := by
    intro positive
    exact (not_lt_of_ge negative.le) ((chart.cup_sign i j k).mp positive)
  have c₀ := asCap 0 1 2 (reverseTurn 0 1 2 (oldTurn 0 1 2 (by decide) (by decide) (by decide)))
  have c₁ := asCap 1 2 3 (reverseTurn 1 2 3 (oldTurn 1 2 3 (by decide) (by decide) (by decide)))
  have c₂ := asCap 2 3 4 (reverseTurn 2 3 4 (oldTurn 2 3 4 (by decide) (by decide) (by decide)))
  have c₃ := asCap 3 4 5 (reverseTurn 3 4 5 newTurn)
  have sixCap : (colorConfig chart.cup true).Cap (List.range 6) := by
    change (colorConfig chart.cup true).Cap [0,1,2,3,4,5]
    exact Config.Cap.cons3.mpr ⟨by decide,c₀,Config.Cap.cons3.mpr ⟨by decide,c₁,
      Config.Cap.cons3.mpr ⟨by decide,c₂,Config.Cap.cons3.mpr ⟨by decide,c₃,
        Config.Cap.pair.mpr (by decide)⟩⟩⟩⟩
  have labelsIn : (List.range 6).In (Finset.range 6) :=
    fun a ha => Finset.mem_range.mpr (List.mem_range.mp ha)
  apply ES7ProjectiveTransfer.root_cap_heptagon p positive ordered _ S origin within
  intro i j k ij jk
  have neg := ES8BaekGeometry.cap_list_all chart (List.range 6) labelsIn sixCap
    i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt)
    k.val (List.mem_range.mpr k.isLt) ij jk
  dsimp only at neg
  rwa [ES8BaekGeometry.pointAt_eq chart _ i.isLt, ES8BaekGeometry.pointAt_eq chart _ j.isLt,
    ES8BaekGeometry.pointAt_eq chart _ k.isLt] at neg

end ES79.Balanced
