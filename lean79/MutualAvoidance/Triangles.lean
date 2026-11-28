import MutualAvoidance.Chains

/-! A positive three-chain with its opposite viewpoint retained. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating

structure ViewTriangle (B : Finset Point) (a : Point) where
  point : Nat → Point
  cyclic : CyclicPositive 3 point
  mem_half : ∀ {i}, i < 3 → point i ∈ B
  rooted : ∀ i j, i < j → j < 3 → 0 < orient (point i) (point j) a

namespace ViewTriangle

variable {B : Finset Point} {a : Point}

def Eligible (C : ViewTriangle B a) (p : Point) : Prop :=
  ∀ i j, i < j → j < 3 → 0 < orient (C.point i) (C.point j) p

theorem same_side {A : Finset Point} (C : ViewTriangle B a) (aIn : a ∈ A) (side : SameSecantSide B A)
    {i j : Nat} (ij : i < j) (hj : j < 3) (q : Point) (qIn : q ∈ A) :
    0 < orient (C.point i) (C.point j) q := by
  have hi := ij.trans hj
  have ne := cyclic_points_distinct 3 (by decide) C.point C.cyclic i j hi hj ij
  exact pos_of_mul_pos_left (side _ (C.mem_half hi) _ (C.mem_half hj) ne q qIn a aIn) (C.rooted i j ij hj).le

theorem orient_negated (x y z : Point) : orient (-x) (-y) (-z) = orient x y z := by
  simp only [orient,Prod.fst_neg,Prod.snd_neg]
  ring

noncomputable def negated (C : ViewTriangle B a) : ViewTriangle (B.image Neg.neg) (-a) where
  point i := -C.point i
  cyclic := fun i j k ij jk h => by simpa only [orient_negated] using C.cyclic i j k ij jk h
  mem_half := fun h => Finset.mem_image_of_mem _ (C.mem_half h)
  rooted := fun i j ij h => by simpa only [orient_negated] using C.rooted i j ij h

end ViewTriangle

noncomputable def RankedChain.asTriangle {B : Finset Point} {a : Point} {order : RootedOrder B a}
    (C : RankedChain order 3) : ViewTriangle B a where
  point := C.point
  cyclic := C.cyclic
  mem_half := C.mem_half
  rooted := fun i j ij hj => by
    rw [C.point_eq (ij.trans hj),C.point_eq hj]
    exact order.turns _ _ (C.increasing ij) (C.in_range _)

end ES79.MutualAvoidance
