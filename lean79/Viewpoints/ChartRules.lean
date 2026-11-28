import Viewpoints.Packets
import ES7ProjectiveTransfer

/-! Moving the image of the opposite viewpoint to the front of the
order and then moving its preimage to the end. -/
namespace ES79.Viewpoints

open ES8Geometry ES8Projective ES8BoundaryGeometry ES8PlanarChains
open ES79.Alternating ES79.Hexagons

noncomputable def viewProject (p : Point) : Point := (p.2/p.1,1/p.1)

theorem viewProject_orient (a b c : Point) (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0) :
    orient (viewProject a) (viewProject b) (viewProject c) = orient a b c / (a.1*b.1*c.1) := by
  have reflect_eq (q : Point) : viewProject q = reflect (project q) := by
    ext <;> simp [viewProject,reflect,project,neg_div]
  rw [reflect_eq,reflect_eq,reflect_eq,orient_reflect,project_orient _ _ _ ha hb hc]
  ring

noncomputable def turnSign (a b c : Point) : Bool :=
  @decide _ (Classical.propDecidable (0 < orient a b c))

theorem turnSign_pos {a b c : Point} (positive : 0 < orient a b c) : turnSign a b c = true := by
  classical
  simp [turnSign,positive]

theorem turnSign_neg {a b c : Point} (negative : orient a b c < 0) : turnSign a b c = false := by
  classical
  simp [turnSign,not_lt_of_ge negative.le]

theorem pos_of_turnSign {a b c : Point} (sign : turnSign a b c = true) : 0 < orient a b c := by
  classical
  simpa [turnSign] using sign

theorem chart_sign_same {a b c : Point} (ha : 0 < a.1) (hb : 0 < b.1) (hc : 0 < c.1) :
    turnSign (viewProject a) (viewProject b) (viewProject c) = turnSign a b c := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [turnSign,decide_eq_true_eq,
    viewProject_orient _ _ _ (ne_of_gt ha) (ne_of_gt hb) (ne_of_gt hc)]
  exact div_pos_iff_of_pos_right (mul_pos (mul_pos ha hb) hc)

theorem original_sign_opposite {a b q : Point} (ha : 0 < a.1) (hb : 0 < b.1) (hq : q.1 < 0)
    (noncollinear : orient a b q ≠ 0) :
    turnSign a b q = !turnSign (viewProject a) (viewProject b) (viewProject q) := by
  have denom := mul_neg_of_pos_of_neg (mul_pos ha hb) hq
  have determinant := viewProject_orient a b q (ne_of_gt ha) (ne_of_gt hb) (ne_of_lt hq)
  rcases lt_or_gt_of_ne noncollinear with negative | positive
  · rw [turnSign_neg negative, turnSign_pos (determinant.symm ▸ div_pos_of_neg_of_neg negative denom)]
    rfl
  · rw [turnSign_pos positive, turnSign_neg (determinant.symm ▸ div_neg_of_pos_of_neg positive denom)]
    rfl

theorem chart_general {a b c : Point} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0)
    (general : orient a b c ≠ 0) : orient (viewProject a) (viewProject b) (viewProject c) ≠ 0 := by
  rw [viewProject_orient a b c ha hb hc]
  exact div_ne_zero general (mul_ne_zero (mul_ne_zero ha hb) hc)

theorem root_turn_of_radial_order {a b : Point} (ha : 0 < a.1) (hb : 0 < b.1)
    (rank : (viewProject a).1 < (viewProject b).1) : 0 < orient a b (0,0) := by
  rw [orient_rotate a b (0,0),orient_rotate b (0,0) a]
  rw [ES7ProjectiveTransfer.radial_identity _ _ (ne_of_gt ha) (ne_of_gt hb)]
  exact mul_pos (mul_pos ha hb) (sub_pos.mpr rank)

theorem turnSign_cyclic (a b c : Point) : turnSign a b c = turnSign b c a := by
  simp only [turnSign,orient_rotate a b c]

theorem ordered_turnSigns (a b c d : Point) (ab : a.1 < b.1) (bc : b.1 < c.1) (cd : c.1 < d.1)
    (abc : orient a b c ≠ 0) (abd : orient a b d ≠ 0) (acd : orient a c d ≠ 0) (bcd : orient b c d ≠ 0) :
    coherent (turnSign a b c) (turnSign a b d) (turnSign a c d) (turnSign b c d) = true :=
  ordered_quad_signs a b c d ab bc cd abc abd acd bcd

theorem turn_below_between {a b q : Point} (aq : a.1 < q.1) (qb : q.1 < b.1)
    (belowA : q.2 < a.2) (belowB : q.2 < b.2) : orient a b q < 0 := by
  have left := mul_neg_of_pos_of_neg (sub_pos.mpr qb) (sub_neg.mpr belowA)
  have right := mul_neg_of_pos_of_neg (sub_pos.mpr aq) (sub_neg.mpr belowB)
  unfold orient
  linarith only [left,right]

theorem four_of_flanking_pairs {a b q c d : Point}
    (ab : a.1 < b.1) (bq : b.1 < q.1) (qc : q.1 < c.1) (cd : c.1 < d.1)
    (belowB : q.2 < b.2) (belowC : q.2 < c.2)
    (leftBelow : 0 < orient a b q) (rightBelow : 0 < orient c d q) :
    0 < orient a b c ∧ 0 < orient a b d ∧ 0 < orient a c d ∧ 0 < orient b c d := by
  have leftSlope : b.2-a.2 < 0 := by
    by_contra! nonneg
    have below := mul_neg_of_pos_of_neg (sub_pos.mpr ab) (sub_neg.mpr belowB)
    have rise := mul_nonneg nonneg (sub_nonneg.mpr bq.le)
    unfold orient at leftBelow
    linarith only [below,rise,leftBelow]
  have rightSlope : 0 < d.2-c.2 := by
    by_contra! nonpos
    have below := mul_neg_of_pos_of_neg (sub_pos.mpr cd) (sub_neg.mpr belowC)
    have rise := mul_nonneg_of_nonpos_of_nonpos nonpos (sub_nonpos.mpr qc.le)
    unfold orient at rightBelow
    linarith only [below,rise,rightBelow]
  have abc : 0 < orient a b c := by
    have lift := mul_pos (sub_pos.mpr ab) (sub_pos.mpr belowC)
    have m := mul_neg_of_neg_of_pos leftSlope (sub_pos.mpr qc)
    unfold orient at leftBelow ⊢
    linarith only [leftBelow,lift,m]
  have bcd : 0 < orient b c d := by
    rw [orient_rotate]
    have lift := mul_pos (sub_pos.mpr cd) (sub_pos.mpr belowB)
    have m := mul_neg_of_pos_of_neg rightSlope (sub_neg.mpr bq)
    unfold orient at rightBelow ⊢
    linarith only [rightBelow,lift,m]
  obtain ⟨abd,acd⟩ := positive_four a b c d ab (bq.trans qc) cd abc bcd
  exact ⟨abc,abd,acd,bcd⟩

/-- When every bad old secant is to the right of the opposite image,
putting this image first still gives admissible four-sign packets. -/
theorem opposite_image_first {q a b c : Point} (ab : a.1 < b.1) (bc : b.1 < c.1)
    (qab : orient q a b ≠ 0) (qac : orient q a c ≠ 0) (qbc : orient q b c ≠ 0)
    (abc : orient a b c ≠ 0) (qa : q.1 ≠ a.1)
    (afterAB : 0 < orient q a b → q.1 < a.1)
    (afterAC : 0 < orient q a c → q.1 < a.1)
    (afterBC : 0 < orient q b c → q.1 < b.1) :
    coherent (turnSign q a b) (turnSign q a c) (turnSign q b c) (turnSign a b c) = true := by
  rcases lt_or_gt_of_ne qa with first | other
  · exact ordered_turnSigns q a b c first ab bc qab qac qbc abc
  have turnAB : orient q a b < 0 := (le_of_not_gt fun pos => (lt_asymm other) (afterAB pos)).lt_of_ne qab
  have turnAC : orient q a c < 0 := (le_of_not_gt fun pos => (lt_asymm other) (afterAC pos)).lt_of_ne qac
  rcases lt_or_gt_of_ne qbc with turnBC | turnBC
  · simp [coherent,turnSign_neg turnAB,turnSign_neg turnAC,turnSign_neg turnBC]
  have qb := afterBC turnBC
  have aqb : 0 < orient a q b := by
    rw [orient_swap_first q a b]
    exact neg_pos.mpr turnAB
  have aqc : 0 < orient a q c := by
    rw [orient_swap_first q a c]
    exact neg_pos.mpr turnAC
  have original := ordered_turnSigns a q b c other qb bc (ne_of_gt aqb) (ne_of_gt aqc) abc qbc
  have middle := coherent_same_endpoints original ((turnSign_pos aqb).trans (turnSign_pos turnBC).symm)
  have old := middle.2.trans (turnSign_pos aqb)
  simp [coherent,turnSign_neg turnAB,turnSign_neg turnAC,turnSign_pos turnBC,old]

theorem rotate_negate_packet {a b c d : Bool} (h : coherent a b c d = true) :
    coherent d (!a) (!b) (!c) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [coherent]

end ES79.Viewpoints
