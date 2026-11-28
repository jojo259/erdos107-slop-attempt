import MutualAvoidance.Crossings
import Mathlib.Order.Interval.Set.Infinite

/-! Ray intervals in a half-plane through the insertion point. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating

theorem lt_first_on_hull {S : Set Point} {t : ℝ} (all : ∀ x ∈ S, t < x.1) {z : Point}
    (inside : z ∈ convexHull ℝ S) : t < z.1 := by
  have cv : Convex ℝ {x : Point | t < x.1} := by
    intro a ha b hb s u hs hu sum
    change t < a.1 at ha
    change t < b.1 at hb
    simp only [Set.mem_setOf_eq,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    have scaled : 0 < s*(a.1-t)+u*(b.1-t) := by
      rcases lt_or_eq_of_le hs with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr ha)) (mul_nonneg hu (sub_nonneg.mpr hb.le))
      · have hu' : 0 < u := by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg hs (sub_nonneg.mpr ha.le)) (mul_pos hu' (sub_pos.mpr hb))
    linarith only [scaled,congrArg (t * ·) sum]
  exact convexHull_min all cv inside

theorem positive_secant_on_hull {S : Set Point} {a b z : Point} (all : ∀ x ∈ S, 0 < orient a b x)
    (inside : z ∈ convexHull ℝ S) : 0 < orient a b z := by
  have cv : Convex ℝ {x : Point | 0 < orient a b x} := by
    intro x hx y hy s t hs ht sum
    change 0 < orient a b x at hx
    change 0 < orient a b y at hy
    change 0 < orient a b (s • x+t • y)
    have identity : orient a b (s • x+t • y) = s*orient a b x+t*orient a b y := by
      simp only [orient,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      linear_combination ((b.1-a.1)*a.2-(b.2-a.2)*a.1)*sum
    rw [identity]
    rcases lt_or_eq_of_le hs with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg ht hy.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs hx.le) (mul_pos (by linarith) hy)
  exact convexHull_min all cv inside

theorem ray_after {a b : Point} (aPos : 0 < a.1) (bPos : 0 < b.1) :
    raySlope a < raySlope b ↔ 0 < orient (0,0) a b := by
  rw [ray_orient (ne_of_gt aPos) (ne_of_gt bPos),mul_pos_iff_of_pos_left (mul_pos aPos bPos),sub_pos]

theorem ray_after_left {a b : Point} (aNeg : a.1 < 0) (bNeg : b.1 < 0) :
    raySlope a < raySlope b ↔ 0 < orient (0,0) a b := by
  rw [ray_orient (ne_of_lt aNeg) (ne_of_lt bNeg),mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg aNeg bNeg),sub_pos]

theorem point_on_ray_in_segment {a b : Point} {t s : ℝ}
    (aPos : 0 < s*a.1) (bPos : 0 < s*b.1) (lower : raySlope a < t) (upper : t < raySlope b) :
    ∃ z ∈ openSegment ℝ a b, 0 < s*z.1 ∧ raySlope z = t := by
  have sNZ : s ≠ 0 := fun eq => by simp [eq] at aPos
  have na : a.1 ≠ 0 := fun eq => by simp [eq] at aPos
  have nb : b.1 ≠ 0 := fun eq => by simp [eq] at bPos
  let L := s*a.1*(t-raySlope a)
  let R := s*b.1*(raySlope b-t)
  have lPos : 0 < L := mul_pos aPos (sub_pos.mpr lower)
  have rPos : 0 < R := mul_pos bPos (sub_pos.mpr upper)
  have denom : 0 < L+R := add_pos lPos rPos
  let u := R/(L+R)
  let v := L/(L+R)
  let z : Point := u • a+v • b
  have uPos : 0 < u := div_pos rPos denom
  have vPos : 0 < v := div_pos lPos denom
  have total : u+v=1 := by
    dsimp [u,v]
    rw [← add_div,add_comm R L,div_self (ne_of_gt denom)]
  have zPos : 0 < s*z.1 := by
    have pos := add_pos (mul_pos uPos aPos) (mul_pos vPos bPos)
    simp only [z,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linarith only [pos]
  refine ⟨z,⟨u,v,uPos,vPos,total,rfl⟩,zPos,?_⟩
  have nz : z.1 ≠ 0 := fun eq => by simp [eq] at zPos
  apply (div_eq_iff nz).mpr
  have abscissa (x : Point) (nx : x.1 ≠ 0) : x.2 = x.1 * raySlope x := by
    unfold raySlope
    rw [mul_comm,div_mul_cancel₀ _ nx]
  have aEq := abscissa a na
  have bEq := abscissa b nb
  have bal : u*L = v*R := by dsimp [u,v]; ring
  change z.2 = t*z.1
  apply mul_left_cancel₀ sNZ
  simp only [z,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  unfold L R at bal
  linear_combination -bal + (s*u)*aEq + (s*v)*bEq

theorem ray_slope_between {a b z : Point} (aPos : 0 < a.1) (bPos : 0 < b.1)
    (ab : raySlope a < raySlope b) (hz : z ∈ openSegment ℝ a b) :
    0 < z.1 ∧ raySlope a < raySlope z ∧ raySlope z < raySlope b := by
  obtain ⟨s,t,hs,ht,_,rfl⟩ := hz
  have zPos : 0 < (s • a+t • b).1 := by
    simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul] using add_pos (mul_pos hs aPos) (mul_pos ht bPos)
  have orientation := (ray_after aPos bPos).mp ab
  have i : orient (0,0) a (s • a+t • b) = t * orient (0,0) a b := by
    simp only [orient,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have j : orient (0,0) (s • a+t • b) b = s * orient (0,0) a b := by
    simp only [orient,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  exact ⟨zPos,(ray_after aPos zPos).mpr (i.symm ▸ mul_pos ht orientation),
    (ray_after zPos bPos).mpr (j.symm ▸ mul_pos hs orientation)⟩

theorem crossing_in_open_segment {a x y : Point}
    (changeSide : orient (0,0) a x * orient (0,0) a y < 0) :
    ∃ z ∈ openSegment ℝ x y, orient (0,0) a z = 0 := by
  let L := |orient (0,0) a x|
  let R := |orient (0,0) a y|
  have lx : 0 < L := abs_pos.mpr (fun zero => by simp [zero] at changeSide)
  have ry : 0 < R := abs_pos.mpr (fun zero => by simp [zero] at changeSide)
  have nz := ne_of_gt (add_pos lx ry)
  let s := R/(L+R)
  let t := L/(L+R)
  have sp : 0 < s := div_pos ry (add_pos lx ry)
  have tp : 0 < t := div_pos lx (add_pos lx ry)
  have total : s+t=1 := by
    dsimp [s,t]
    rw [← add_div,add_comm R L,div_self nz]
  refine ⟨s • x+t • y,⟨s,t,sp,tp,total,rfl⟩,?_⟩
  have linear : orient (0,0) a (s • x+t • y) = s * orient (0,0) a x + t * orient (0,0) a y := by
    simp only [orient,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [linear]
  dsimp [s,t,L,R]
  rcases mul_neg_iff.mp changeSide with ⟨xp,yn⟩ | ⟨xn,yp⟩
  · simp only [abs_of_pos xp,abs_of_neg yn]; ring
  · simp only [abs_of_neg xn,abs_of_pos yp]; ring

theorem slope_generic {A : Finset Point} {z : Point} (zPos : 0 < z.1)
    (new : (0,0) ∉ A) (outside : raySlope z ∉ A.image raySlope) :
    ∀ a ∈ A, orient (0,0) a z ≠ 0 := by
  classical
  intro a ha col
  have nonzero := x_nonzero_of_same_ray (fun eq => new (eq ▸ ha)) zPos col
  have eq := same_ray_slope nonzero (ne_of_gt zPos) col
  exact outside (Finset.mem_image.mpr ⟨a,ha,eq⟩)

end ES79.MutualAvoidance
