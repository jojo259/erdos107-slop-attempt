import MutualAvoidance.InteriorIntervals

/-! The common ray is incompatible with the positive four-chain seen
from the opposite triangle. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating ES79.Balanced

theorem eligible_triangle_on_one_side {A B : Finset Point} {b z : Point}
    (bIn : b ∈ B) (same : SameSecantSide A B) (F : RootedFour A z)
    (aNeg : ∀ x ∈ A, x.1 < 0) (zPos : 0 < z.1) (zIn : z ∈ convexHull ℝ (↑B : Set Point))
    (clear : raySlope z ∉ A.image raySlope) :
    ∃ C : ViewTriangle A b, C.Eligible (0,0) ∧
      (raySlope (C.point 2) < raySlope z ∨ raySlope z < raySlope (C.point 0)) := by
  classical
  have oldNeg {i : Nat} (hi : i < 4) (ip : i ≠ F.apex) : (F.point i).1 < 0 := aNeg _ (F.old_mem hi ip)
  have sameRay {i : Nat} (hi : i < 4) (ip : i ≠ F.apex) : raySlope (F.point i) ≠ raySlope z :=
    fun eq => clear (Finset.mem_image.mpr ⟨_,F.old_mem hi ip,eq⟩)
  have turn (i : Nat) (hi : i < 4) (ip : i ≠ F.apex) :
      orient (F.point F.apex) (F.point i) z = (F.point i).1*z.1*(raySlope z-raySlope (F.point i)) := by
    rw [F.apexPoint,ray_orient (ne_of_lt (oldNeg hi ip)) (ne_of_gt zPos)]
  have earlier {i : Nat} (hi : i < 4) (ip : i ≠ F.apex) (left : raySlope (F.point i) < raySlope z) : i < F.apex := by
    apply (ordering_at_positive_root F.rooted hi F.apexBound).2
    rw [turn i hi ip]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (oldNeg hi ip) zPos) (sub_pos.mpr left)
  have later {i : Nat} (hi : i < 4) (ip : i ≠ F.apex) (right : raySlope z < raySlope (F.point i)) : F.apex < i := by
    apply (ordering_at_positive_root F.rooted hi F.apexBound).1
    rw [turn i hi ip]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (oldNeg hi ip) zPos) (sub_neg.mpr right)
  have noStraddle {i j : Nat} (hi : i < 4) (hj : j < 4) (ip : i ≠ F.apex) (jp : j ≠ F.apex)
      (left : raySlope (F.point i) < raySlope z) (right : raySlope z < raySlope (F.point j)) : False := by
    have ip' := earlier hi ip left
    have pj' := later hj jp right
    have neg := (ordered_pair_relative_to_root F.cyclic (ip'.trans pj') hj F.apexBound).1 ⟨ip',pj'⟩
    rw [F.apexPoint] at neg
    have turn := (ray_after_left (oldNeg hi ip) (oldNeg hj jp)).mp (left.trans right)
    rw [orient_rotate (0,0) (F.point i) (F.point j)] at turn
    exact (lt_asymm neg) turn
  have oneSide : (∀ i < 4, i ≠ F.apex → raySlope (F.point i) < raySlope z) ∨
      (∀ i < 4, i ≠ F.apex → raySlope z < raySlope (F.point i)) := by
    by_cases left : ∀ i < 4, i ≠ F.apex → raySlope (F.point i) < raySlope z
    · exact Or.inl left
    push Not at left
    obtain ⟨j,j4,jp,jBeyond⟩ := left
    have right := lt_of_le_of_ne jBeyond (sameRay j4 jp).symm
    right
    intro i i4 ip
    apply lt_of_le_of_ne _ (sameRay i4 ip).symm
    exact le_of_not_gt (fun short => noStraddle i4 j4 ip jp short right)
  let D := (Finset.range 4).erase F.apex
  have card : D.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr F.apexBound),Finset.card_range]
  let idx := D.orderEmbOfFin card
  have bounds (i : Fin 3) : idx i < 4 := Finset.mem_range.mp (Finset.mem_of_mem_erase (D.orderEmbOfFin_mem card i))
  have distinct (i : Fin 3) : idx i ≠ F.apex := Finset.ne_of_mem_erase (D.orderEmbOfFin_mem card i)
  let pts (i : Nat) : Point := if hi : i < 3 then F.point (idx ⟨i,hi⟩) else (0,0)
  have atPts {i : Nat} (hi : i < 3) : pts i = F.point (idx ⟨i,hi⟩) := dif_pos hi
  have within {i : Nat} (hi : i < 3) : pts i ∈ A := by
    rw [atPts hi]
    exact F.old_mem (bounds _) (distinct _)
  have cycle : CyclicPositive 3 pts := by
    intro i j k ij jk k3
    rw [atPts (ij.trans (jk.trans k3)),atPts (jk.trans k3),atPts k3]
    exact F.cyclic _ _ _ (idx.strictMono ij) (idx.strictMono jk) (bounds _)
  have atB (i j : Nat) (ij : i < j) (j3 : j < 3) : 0 < orient (pts i) (pts j) b := by
    have i3 := ij.trans j3
    let ei := idx ⟨i,i3⟩
    let ej := idx ⟨j,j3⟩
    have inc : ei < ej := idx.strictMono ij
    have different : pts i ≠ pts j := by
      rw [atPts i3,atPts j3]
      exact fun eq => (ne_of_lt inc) (F.inj (bounds _) (bounds _) eq)
    apply pos_of_mul_pos_left
      (same_secant_on_hull ⟨b,bIn⟩ same (within i3) (within j3) different (subset_convexHull ℝ _ bIn) zIn)
    rw [atPts i3,atPts j3]
    exact (F.rooted _ _ inc (bounds _)).le
  let C : ViewTriangle A b := ⟨pts,cycle,within,atB⟩
  refine ⟨C,?_,?_⟩
  · intro i j ij j3
    have i3 := ij.trans j3
    let ei := idx ⟨i,i3⟩
    let ej := idx ⟨j,j3⟩
    have inc : ei < ej := idx.strictMono ij
    change 0 < orient (pts i) (pts j) (0,0)
    rw [atPts i3,atPts j3,← F.apexPoint]
    apply (ordered_pair_relative_to_root F.cyclic inc (bounds _) F.apexBound).2
    rcases oneSide with low | high
    · exact Or.inr (earlier (bounds _) (distinct _) (low ej (bounds _) (distinct _)))
    · exact Or.inl (later (bounds _) (distinct _) (high ei (bounds _) (distinct _)))
  rcases oneSide with low | high
  · left
    change raySlope (pts 2) < raySlope z
    rw [atPts (by decide : (2 : Nat) < 3)]
    exact low _ (bounds _) (distinct _)
  · right
    change raySlope z < raySlope (pts 0)
    rw [atPts (by decide : (0 : Nat) < 3)]
    exact high _ (bounds _) (distinct _)

theorem shifted_interior_impossible {A B : Finset Point} (cfg : InsertionHypotheses A B (0,0))
    (aNeg : ∀ x ∈ A, x.1 < 0) (bPos : ∀ x ∈ B, 0 < x.1)
    (pairA : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ OppositeTo B x y (0,0))
    (pairB : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ OppositeTo A x y (0,0)) : False := by
  have sep : StrictlySeparated A B := ⟨(1,0),fun x hx y hy => by
    simpa [projection] using (aNeg x hx).trans (bPos y hy)⟩
  have horiz (x : Point) (hx : x ∈ insert (0,0) A) (y : Point) (hy : y ∈ B) : x.1 < y.1 := by
    rcases Finset.mem_insert.mp hx with rfl | old
    · exact bPos y hy
    exact (aNeg x old).trans (bPos y hy)
  have new : (0,0) ∉ A := fun mem => cfg.fresh (Finset.mem_union_left _ mem)
  obtain ⟨a,aIn,b,bIn,orderA,orderB,C,N,cOld,nGood⟩ := eligible_pair_from_separating_secants
    cfg.sizeA cfg.sizeB ⟨sep,cfg.ab,cfg.ba⟩ cfg.general pairA pairB cfg.avoid
  let D := N.asTriangle
  have dGood : D.Eligible (0,0) := nGood
  obtain ⟨t,lo,hi,clear,all⟩ := common_eligible_ray aIn bIn cfg aNeg bPos D dGood
  have d0 := D.mem_half (by decide : (0 : Nat) < 3)
  have d2 := D.mem_half (by decide : (2 : Nat) < 3)
  obtain ⟨z,between,pos,tEq⟩ := point_on_ray_in_segment (s := 1) (by simpa using bPos _ d0) (by simpa using bPos _ d2) lo hi
  have zIn : z ∈ convexHull ℝ (↑B : Set Point) := segment_subset_convexHull d0 d2
    (openSegment_subset_segment ℝ _ _ between)
  have zPos : 0 < z.1 := by simpa using pos
  have zClear : raySlope z ∉ A.image raySlope := fun yes => clear (tEq ▸ yes)
  obtain ⟨F⟩ := rooted_four_from_hull cfg.sizeA aIn D horiz cfg.ab cfg.ba cfg.general new cfg.avoid zIn
    (slope_generic zPos new zClear)
  obtain ⟨Q,qGood,oneSide⟩ := eligible_triangle_on_one_side bIn cfg.ab F aNeg zPos zIn zClear
  obtain ⟨onLeft,onRight⟩ := all Q qGood
  rw [tEq] at oneSide
  exact oneSide.elim (not_lt_of_ge onRight.le) (not_lt_of_ge onLeft.le)

end ES79.MutualAvoidance
