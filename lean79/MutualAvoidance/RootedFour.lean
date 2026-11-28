import MutualAvoidance.Eligible
import MutualAvoidance.Rays
import MutualAvoidance.Triangles

/-! A rooted four-chain seen from a point in the opposite hull. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating ES79.Balanced ES79.Viewpoints

theorem same_secant_on_hull {A B : Finset Point} (nonempty : B.Nonempty)
    (same : SameSecantSide A B) {a b : Point} (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b)
    {x y : Point} (hx : x ∈ convexHull ℝ (↑B : Set Point)) (hy : y ∈ convexHull ℝ (↑B : Set Point)) :
    0 < orient a b x * orient a b y := by
  obtain ⟨q,hq⟩ := nonempty
  have nz : orient a b q ≠ 0 := fun zero => by
    have square := same a ha b hb ab q hq q hq
    simp [zero] at square
  rcases lt_or_gt_of_ne nz with neg | pos
  · have all (r : Point) (hr : r ∈ (↑B : Set Point)) : 0 < orient b a r := by
      rw [orient_swap_first]
      exact neg_pos.mpr (neg_of_mul_pos_left (same a ha b hb ab r hr q hq) neg.le)
    have first := positive_secant_on_hull all hx
    have second := positive_secant_on_hull all hy
    rw [orient_swap_first] at first second
    exact mul_pos_of_neg_of_neg (neg_pos.mp first) (neg_pos.mp second)
  · have all (r : Point) (hr : r ∈ (↑B : Set Point)) : 0 < orient a b r :=
      pos_of_mul_pos_left (same a ha b hb ab r hr q hq) pos.le
    exact mul_pos (positive_secant_on_hull all hx) (positive_secant_on_hull all hy)

structure RootedFour (A : Finset Point) (z : Point) where
  point : Nat → Point
  cyclic : CyclicPositive 4 point
  rooted : ∀ i j, i < j → j < 4 → 0 < orient (point i) (point j) z
  within : ∀ i, i < 4 → point i ∈ insert (0,0) A
  apex : Nat
  apexBound : apex < 4
  apexPoint : point apex = (0,0)

namespace RootedFour

variable {A : Finset Point} {z : Point}

theorem inj (C : RootedFour A z) {i j : Nat} (hi : i < 4) (hj : j < 4) (same : C.point i = C.point j) : i = j := by
  rcases lt_trichotomy i j with smaller | equal | greater
  · exact False.elim (cyclic_points_distinct 4 (by decide) C.point C.cyclic i j hi hj smaller same)
  · exact equal
  · exact False.elim (cyclic_points_distinct 4 (by decide) C.point C.cyclic j i hj hi greater same.symm)

theorem old_mem (C : RootedFour A z) {i : Nat} (hi : i < 4) (old : i ≠ C.apex) : C.point i ∈ A :=
  (Finset.mem_insert.mp (C.within i hi)).resolve_left (fun eq => old (C.inj hi C.apexBound (eq.trans C.apexPoint.symm)))

end RootedFour

theorem rooted_four_from_hull {A B : Finset Point} {a z : Point}
    (sizeA : A.card = 16) (aIn : a ∈ A) (triangle : ViewTriangle B a)
    (horiz : ∀ x ∈ insert (0,0) A, ∀ y ∈ B, x.1 < y.1)
    (ab : SameSecantSide A B) (ba : SameSecantSide B A)
    (general : ES8Final.GeneralPosition (insert (0,0) (A ∪ B))) (new : (0,0) ∉ A)
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (↑(insert (0,0) (A ∪ B)) : Set Point))
    (zIn : z ∈ convexHull ℝ (↑B : Set Point)) (offLines : ∀ x ∈ A, orient (0,0) x z ≠ 0) :
    Nonempty (RootedFour A z) := by
  classical
  let X := insert (0,0) A
  have Bnonempty : B.Nonempty := ⟨_,triangle.mem_half (by decide : 0 < 3)⟩
  have ahead (x : Point) (hx : x ∈ X) : x.1 < z.1 := lt_first_on_hull (horiz x hx) zIn
  have xIn (x : Point) (hx : x ∈ X) : x ∈ insert (0,0) (A ∪ B) := by
    rcases Finset.mem_insert.mp hx with rfl | old
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ old)
  have last {x y : Point} (hx : x ∈ X) (hy : y ∈ X) (xy : x ≠ y) : orient x y z ≠ 0 := by
    rcases Finset.mem_insert.mp hx with rfl | xOld
    · exact offLines y ((Finset.mem_insert.mp hy).resolve_left xy.symm)
    rcases Finset.mem_insert.mp hy with rfl | yOld
    · rw [orient_swap_first]
      exact neg_ne_zero.mpr (offLines x xOld)
    intro flat
    have both := same_secant_on_hull Bnonempty ab xOld yOld xy zIn zIn
    simp [flat] at both
  have gp : ES8Final.GeneralPosition (insert z X) := by
    intro x hx y hy w hw xy yw xw
    rcases Finset.mem_insert.mp hx with atRoot | xOld
    · subst x
      rw [orient_rotate z y w]
      exact last ((Finset.mem_insert.mp hy).resolve_left xy.symm) ((Finset.mem_insert.mp hw).resolve_left xw.symm) yw
    rcases Finset.mem_insert.mp hy with atRoot | yOld
    · subst y
      rw [orient_swap_last x w z]
      exact neg_ne_zero.mpr (last xOld ((Finset.mem_insert.mp hw).resolve_left yw.symm) xw)
    rcases Finset.mem_insert.mp hw with rfl | wOld
    · exact last xOld yOld xy
    exact general x (xIn x xOld) y (xIn y yOld) w (xIn w wOld) xy yw xw
  have halfplane : ∃ u : Point, ∀ x ∈ X, 0 < projection u (x-z) := by
    refine ⟨(-1,0),fun x hx => ?_⟩
    change 0 < -1*(x.1-z.1)+0*(x.2-z.2)
    linarith [ahead x hx]
  obtain ⟨order⟩ := rooted_order_exists X z ⟨(0,0),Finset.mem_insert_self _ _⟩ gp halfplane
  have sizeX : X.card = 17 := by rw [Finset.card_insert_of_notMem new,sizeA]
  have sizeLabels : Nat.choose (7-1) 2 + 2 ≤ (Finset.range X.card).card := by
    rw [Finset.card_range,sizeX]
    decide
  have avoidChart : ¬ HasConvexPolygon 7 (order.point '' (↑(Finset.range X.card) : Set Nat)) := by
    rintro ⟨H,card,within,convex⟩
    apply avoid
    refine ⟨H,card,within.trans ?_,convex⟩
    rintro _ ⟨i,hi,rfl⟩
    exact xIn _ (order.mem_old (Finset.mem_range.mp hi))
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,jk,kl,ijk,ijl,ikl,jkl⟩ :=
    (baek_four_or_polygon 7 (by decide) _ sizeLabels order.packets order.inj).resolve_right avoidChart
  let D : Finset Nat := {i,j,k,l}
  have cardD : D.card = 4 := by
    simp [D,ne_of_lt ij,ne_of_lt jk,ne_of_lt kl,ne_of_lt (ij.trans jk),ne_of_lt (jk.trans kl),
      ne_of_lt (ij.trans (jk.trans kl))]
  have bounds (a : Nat) (ha : a ∈ D) : a < X.card := by
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> exact Finset.mem_range.mp (by assumption)
  have all (a : Nat) (ha : a ∈ D) (b : Nat) (hb : b ∈ D) (c : Nat) (hc : c ∈ D)
      (ab' : a < b) (bc' : b < c) : 0 < orient (order.point a) (order.point b) (order.point c) := by
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at ha hb hc
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl <;>
      first | assumption | omega
  obtain ⟨C,_⟩ := chain_from_labels order D 4 cardD bounds all
  have rooted (i j : Nat) (ij : i < j) (j4 : j < 4) : 0 < orient (C.point i) (C.point j) z := by
    rw [C.point_eq (ij.trans j4),C.point_eq j4]
    exact order.turns _ _ (C.increasing ij) (C.in_range _)
  have origin : ∃ i, i < 4 ∧ C.point i = (0,0) := by
    by_contra! never
    have old (i : Nat) (i4 : i < 4) : C.point i ∈ A := (Finset.mem_insert.mp (C.mem_half i4)).resolve_left (never i i4)
    have transfer (i j k : Nat) (ij : i < j) (j4 : j < 4) (k3 : k < 3) :
        0 < orient (C.point i) (C.point j) (triangle.point k) := by
      have distinct : C.point i ≠ C.point j := cyclic_points_distinct 4 (by decide) C.point C.cyclic _ _ (ij.trans j4) j4 ij
      exact pos_of_mul_pos_left (same_secant_on_hull Bnonempty ab (old i (ij.trans j4)) (old j j4) distinct
        (subset_convexHull ℝ _ (triangle.mem_half k3)) zIn) (rooted i j ij j4).le
    apply avoid
    exact convex_of_joined_chains (by decide : 4+3=7) C.cyclic triangle.cyclic transfer
      (fun i j k ij j3 k4 => triangle.same_side aIn ba ij j3 _ (old k k4)) _
      (fun i b => Finset.mem_insert_of_mem (Finset.mem_union_left _ (old i b)))
      (fun i b => Finset.mem_insert_of_mem (Finset.mem_union_right _ (triangle.mem_half b)))
  obtain ⟨apex,apexBound,apexPoint⟩ := origin
  exact ⟨⟨C.point,C.cyclic,rooted,fun _ => C.mem_half,apex,apexBound,apexPoint⟩⟩

end ES79.MutualAvoidance
