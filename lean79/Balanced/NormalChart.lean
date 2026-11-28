import Balanced.MaximumSwitch
import Hexagons.ConsecutiveCorners

/-! Normalize strict separating directions to one affine line in the dual plane. -/
namespace ES79.Balanced

open ES8Geometry ES79.Hexagons

def quarterTurn (u : Point) : Point := (-u.2,u.1)

def normalAt (d : Point) (t : ℝ) : Point := (d.1-t*d.2, d.2+t*d.1)

theorem projection_normalAt (d q : Point) (t : ℝ) :
    projection (normalAt d t) q = projection d q + t * projection (quarterTurn d) q := by
  unfold projection normalAt quarterTurn
  dsimp
  ring

theorem projection_sub (u a b : Point) : projection u (b-a) = projection u b - projection u a := by
  simp only [projection,Prod.fst_sub,Prod.snd_sub]
  ring

theorem norm_square_positive {d : Point} (nonzero : d ≠ (0,0)) : 0 < d.1^2 + d.2^2 := by
  by_contra! nonpos
  apply nonzero
  have x : d.1 = 0 := by nlinarith [sq_nonneg d.1,sq_nonneg d.2]
  have y : d.2 = 0 := by nlinarith [sq_nonneg d.1,sq_nonneg d.2]
  exact Prod.ext x y

theorem normalized_chart {d u : Point} (dot : 0 < projection u d) :
    ∃ (r t : ℝ), 0 < r ∧ normalAt d t = r • u := by
  have nonzero : d ≠ (0,0) := by
    rintro rfl
    simp [projection] at dot
  let square := d.1^2+d.2^2
  let r := square / projection u d
  let t := projection (quarterTurn d) u / projection u d
  refine ⟨r,t,div_pos (norm_square_positive nonzero) dot, ?_⟩
  apply Prod.ext
  · simp only [normalAt,Prod.smul_fst,smul_eq_mul,r,t,square]
    field_simp [ne_of_gt dot]
    unfold projection quarterTurn
    dsimp
    ring
  · simp only [normalAt,Prod.smul_snd,smul_eq_mul,r,t,square]
    field_simp [ne_of_gt dot]
    unfold projection quarterTurn
    dsimp
    ring

theorem normalAt_nonzero {d : Point} (nonzero : d ≠ (0,0)) (t : ℝ) : normalAt d t ≠ (0,0) := by
  intro eq
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  change d.1-t*d.2=0 at hx
  change d.2+t*d.1=0 at hy
  have zero : d.1^2+d.2^2 = 0 := by linear_combination d.1 * hx + d.2 * hy
  exact (ne_of_gt (norm_square_positive nonzero)) zero

theorem strict_side_between {α : Type*} {p : α → Point} {S : Finset α}
    {d : Point} {l t r : ℝ} (lt : l ≤ t) (tr : t ≤ r)
    (left : StrictSide p (normalAt d l) S) (right : StrictSide p (normalAt d r) S) :
    StrictSide p (normalAt d t) S := by
  intro a ha b hb
  have leftGap := left a ha b hb
  have rightGap := right a ha b hb
  simp only [projection_normalAt] at leftGap rightGap ⊢
  by_cases dx : projection (quarterTurn d) (p a) ≤ projection (quarterTurn d) (p b)
  · have bound := mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr dx)
    linarith only [leftGap,bound]
  · have bound := mul_nonneg (sub_nonneg.mpr tr) (sub_nonneg.mpr (le_of_not_ge dx))
    linarith only [rightGap,bound]

theorem orient_eq_zero_of_projection_equal {u a b c : Point} (nonzero : u ≠ (0,0))
    (ab : projection u a = projection u b) (ac : projection u a = projection u c) :
    orient a b c = 0 := by
  unfold projection at ab ac
  unfold orient
  by_cases ux : u.1 = 0
  · have uy : u.2 ≠ 0 := fun uy => nonzero (Prod.ext ux uy)
    simp only [ux,zero_mul,zero_add] at ab ac
    rw [← mul_left_cancel₀ uy ab, ← mul_left_cancel₀ uy ac]
    ring
  · apply (mul_right_inj' ux).mp
    linear_combination ((a.2-c.2) * ab) + ((b.2-a.2) * ac)

theorem turn_at_switch {d a b c : Point} {t : ℝ}
    (nonzero : d ≠ (0,0)) (tie : projection (normalAt d t) a = projection (normalAt d t) b)
    (steeper : projection (quarterTurn d) a < projection (quarterTurn d) b)
    (below : projection (normalAt d t) c < projection (normalAt d t) a) : 0 < orient a b c := by
  let u := normalAt d t
  have edge : 0 < projection (quarterTurn u) b - projection (quarterTurn u) a := by
    have rotated (q : Point) : projection (quarterTurn u) q =
        projection (quarterTurn d) q - t * projection d q := by
      unfold u projection quarterTurn normalAt
      dsimp
      ring
    simp only [projection_normalAt] at tie
    rw [rotated,rotated]
    have positive := mul_pos (show 0 < 1+t^2 by nlinarith [sq_nonneg t]) (sub_pos.mpr steeper)
    nlinarith only [positive,congrArg (t * ·) tie]
  have identity : (u.1^2+u.2^2) * orient a b c =
      (projection u b - projection u a) * (projection (quarterTurn u) c - projection (quarterTurn u) a) -
      (projection (quarterTurn u) b - projection (quarterTurn u) a) * (projection u c - projection u a) := by
    unfold orient projection quarterTurn
    dsimp
    ring
  have flat : projection u b - projection u a = 0 := sub_eq_zero.mpr tie.symm
  rw [flat,zero_mul,zero_sub] at identity
  have positive := neg_pos.mpr (mul_neg_of_pos_of_neg edge (sub_neg.mpr below))
  rw [← identity] at positive
  exact pos_of_mul_pos_right positive (norm_square_positive (normalAt_nonzero nonzero t)).le

theorem turn_on_same_side {u a b c d : Point} (nonzero : u ≠ (0,0))
    (tie : projection u a = projection u b) (sideC : projection u a < projection u c)
    (sideD : projection u a < projection u d) (turn : 0 < orient a b c) : 0 < orient a b d := by
  let n := u.1^2 + u.2^2
  let edge := projection (quarterTurn u) b - projection (quarterTurn u) a
  have nPos : 0 < n := norm_square_positive nonzero
  have identity (q : Point) : n * orient a b q = -edge * (projection u q - projection u a) := by
    have algebra : n * orient a b q =
        (projection u b - projection u a) * (projection (quarterTurn u) q - projection (quarterTurn u) a) -
        edge * (projection u q - projection u a) := by
      unfold n edge orient projection quarterTurn
      dsimp
      ring
    simpa only [tie,sub_self,zero_mul,zero_sub,neg_mul] using algebra
  have pos := mul_pos nPos turn
  rw [identity] at pos
  have posEdge := pos_of_mul_pos_left pos (sub_pos.mpr sideC).le
  have posD := mul_pos posEdge (sub_pos.mpr sideD)
  rw [← identity] at posD
  exact pos_of_mul_pos_right posD nPos.le

end ES79.Balanced
