import Alternating.Determinants
import ES8BalancedGeometry

/-! The four-sign condition for points with strictly increasing abscissae. -/
namespace ES79.Hexagons

open ES8Geometry ES8BalancedGeometry

/-- The four signs of an increasing quadruple change at most once. -/
def coherent (a b c d : Bool) : Bool :=
  (a == b && b == c) || (a == b && c == d) || (b == c && c == d)

def convexQuad (a b c d : Bool) : Bool := a == b && c == d

def OrderedSigns (n : Nat) (turn : Nat → Nat → Nat → Bool) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → d < n →
    coherent (turn a b c) (turn a b d) (turn a c d) (turn b c d) = true

private theorem turn_abd (a b c d : Point) :
    orient a b d * (c.1 - b.1) =
      orient a b c * (d.1 - b.1) + orient b c d * (b.1 - a.1) := by
  unfold orient
  ring

private theorem turn_acd (a b c d : Point) :
    orient a c d * (c.1 - b.1) =
      orient a b c * (d.1 - c.1) + orient b c d * (c.1 - a.1) := by
  unfold orient
  ring

/-- If the first and last determinants have the same sign, all four do. -/
private theorem equal_end_signs (a b c d : Point)
    (ab : a.1 < b.1) (bc : b.1 < c.1) (cd : c.1 < d.1) :
    (0 < orient a b c → 0 < orient b c d → 0 < orient a b d ∧ 0 < orient a c d) ∧
    (orient a b c < 0 → orient b c d < 0 → orient a b d < 0 ∧ orient a c d < 0) := by
  have left := sub_pos.mpr ab
  have center := sub_pos.mpr bc
  have right := sub_pos.mpr cd
  have front := sub_pos.mpr (lt_trans ab bc)
  have back := sub_pos.mpr (lt_trans bc cd)
  constructor
  · intro first last
    have hB : 0 < orient a b d * (c.1 - b.1) := by
      rw [turn_abd]
      exact add_pos (mul_pos first back) (mul_pos last left)
    have hC : 0 < orient a c d * (c.1 - b.1) := by
      rw [turn_acd]
      exact add_pos (mul_pos first right) (mul_pos last front)
    exact ⟨pos_of_mul_pos_left hB center.le, pos_of_mul_pos_left hC center.le⟩
  · intro first last
    have hB : orient a b d * (c.1 - b.1) < 0 := by
      rw [turn_abd]
      exact add_neg (mul_neg_of_neg_of_pos first back) (mul_neg_of_neg_of_pos last left)
    have hC : orient a c d * (c.1 - b.1) < 0 := by
      rw [turn_acd]
      exact add_neg (mul_neg_of_neg_of_pos first right) (mul_neg_of_neg_of_pos last front)
    exact ⟨neg_of_mul_neg_left hB center.le, neg_of_mul_neg_left hC center.le⟩

theorem ordered_quad_signs (a b c d : Point) (ab : a.1 < b.1) (bc : b.1 < c.1) (cd : c.1 < d.1)
    (habc : orient a b c ≠ 0) (habd : orient a b d ≠ 0)
    (hacd : orient a c d ≠ 0) (hbcd : orient b c d ≠ 0) :
    (letI := Classical.propDecidable
     coherent (decide (0 < orient a b c)) (decide (0 < orient a b d))
       (decide (0 < orient a c d)) (decide (0 < orient b c d))) = true := by
  classical
  have endSigns := equal_end_signs a b c d ab bc cd
  have total := ES79.Alternating.affine_sum a b c d
  rcases lt_or_gt_of_ne habc with Aneg | Apos <;> rcases lt_or_gt_of_ne hbcd with Dneg | Dpos
  · have ⟨Bneg,Cneg⟩ := endSigns.2 Aneg Dneg
    simp [coherent, not_lt_of_ge Aneg.le, not_lt_of_ge Bneg.le, not_lt_of_ge Cneg.le,
      not_lt_of_ge Dneg.le]
  · rcases lt_or_gt_of_ne habd with Bneg | Bpos
    · rcases lt_or_gt_of_ne hacd with Cneg | Cpos
      · simp [coherent, not_lt_of_ge Aneg.le, not_lt_of_ge Bneg.le, not_lt_of_ge Cneg.le, Dpos]
      · simp [coherent, not_lt_of_ge Aneg.le, not_lt_of_ge Bneg.le, Cpos, Dpos]
    · have Cpos : 0 < orient a c d := by linarith only [Aneg, Bpos, Dpos, total]
      simp [coherent, not_lt_of_ge Aneg.le, Bpos, Cpos, Dpos]
  · rcases lt_or_gt_of_ne habd with Bneg | Bpos
    · have Cneg : orient a c d < 0 := by linarith only [Apos, Bneg, Dneg, total]
      simp [coherent, Apos, not_lt_of_ge Bneg.le, not_lt_of_ge Cneg.le, not_lt_of_ge Dneg.le]
    · rcases lt_or_gt_of_ne hacd with Cneg | Cpos
      · simp [coherent, Apos, Bpos, not_lt_of_ge Cneg.le, not_lt_of_ge Dneg.le]
      · simp [coherent, Apos, Bpos, Cpos, not_lt_of_ge Dneg.le]
  · have ⟨Bpos,Cpos⟩ := endSigns.1 Apos Dpos
    simp [coherent, Apos, Bpos, Cpos, Dpos]

theorem configuration_ordered_signs {n : Nat} (c : Configuration n) : OrderedSigns n c.cup := by
  intro a b e d ab be ed bound
  let ia : Fin n := ⟨a, by omega⟩
  let ib : Fin n := ⟨b, by omega⟩
  let ie : Fin n := ⟨e, by omega⟩
  let id : Fin n := ⟨d, bound⟩
  have sign (i j k : Fin n) :
      c.cup i.val j.val k.val = @decide _ (Classical.propDecidable (0 < orient (c.point i)
        (c.point j) (c.point k))) := by
    classical
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro positive
      exact decide_eq_true ((c.cup_sign i j k).mp positive)
    · intro positive
      exact (c.cup_sign i j k).mpr (of_decide_eq_true positive)
  have first : ia < ib := ab
  have next : ib < ie := be
  have last : ie < id := ed
  change coherent (c.cup ia.val ib.val ie.val) (c.cup ia.val ib.val id.val)
    (c.cup ia.val ie.val id.val) (c.cup ib.val ie.val id.val) = true
  rw [sign,sign,sign,sign]
  exact ordered_quad_signs _ _ _ _ (c.xOrder first) (c.xOrder next) (c.xOrder last)
    (c.generalPosition ia ib ie first next) (c.generalPosition ia ib id first (lt_trans next last))
    (c.generalPosition ia ie id (lt_trans first next) last) (c.generalPosition ib ie id next last)

end ES79.Hexagons
