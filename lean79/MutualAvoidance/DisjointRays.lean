import MutualAvoidance.RootedFour

/-! Two eligible triangles on the same side have intersecting ray intervals. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating

theorem eligible_slopes {B : Finset Point} {a : Point}
    (C : ViewTriangle B a) (eligible : C.Eligible (0,0))
    (positive : ∀ x ∈ B, 0 < x.1) {i j : Nat} (ij : i < j) (j3 : j < 3) :
    raySlope (C.point i) < raySlope (C.point j) := by
  apply (ray_after (positive _ (C.mem_half (ij.trans j3))) (positive _ (C.mem_half j3))).mpr
  rw [orient_rotate (0,0) (C.point i) (C.point j)]
  exact eligible i j ij j3

private theorem oriented_same_ray {a b z : Point} (bPos : 0 < b.1) (zPos : 0 < z.1)
    (equal : raySlope b = raySlope z) : 0 ≤ orient (0,0) a b * orient (0,0) a z := by
  have bySlope : b.2 = b.1 * raySlope z := by
    rw [← equal,raySlope,mul_comm,div_mul_cancel₀ _ (ne_of_gt bPos)]
  have zySlope : z.2 = z.1 * raySlope z := by rw [raySlope,mul_comm,div_mul_cancel₀ _ (ne_of_gt zPos)]
  have relation : z.1*orient (0,0) a b = b.1*orient (0,0) a z := by
    unfold orient
    dsimp
    rw [bySlope,zySlope]
    ring
  have scaled : z.1*(orient (0,0) a b * orient (0,0) a z) = b.1*(orient (0,0) a z)^2 := by
    linear_combination orient (0,0) a z * relation
  exact nonneg_of_mul_nonneg_right (scaled.symm ▸ mul_nonneg bPos.le (sq_nonneg _)) zPos

private theorem cross_general {A B : Finset Point}
    (general : ES8Final.GeneralPosition (insert (0,0) (A ∪ B)))
    (horiz : ∀ x ∈ insert (0,0) A, ∀ y ∈ B, x.1 < y.1) (new : (0,0) ∉ A)
    {a b : Point} (ha : a ∈ A) (hb : b ∈ B) : orient (0,0) a b ≠ 0 := by
  exact general _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
    _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb)) (fun eq => new (eq.symm ▸ ha))
    (fun eq => (ne_of_lt (horiz a (Finset.mem_insert_of_mem ha) b hb)) (congrArg Prod.fst eq))
    (fun eq => (ne_of_lt (horiz (0,0) (Finset.mem_insert_self _ _) b hb)) (congrArg Prod.fst eq))

private theorem gap_viewpoint {A B : Finset Point} {a : Point}
    (C D : ViewTriangle B a) (gap : raySlope (C.point 2) ≤ raySlope (D.point 0))
    (general : ES8Final.GeneralPosition (insert (0,0) (A ∪ B)))
    (horiz : ∀ x ∈ insert (0,0) A, ∀ y ∈ B, x.1 < y.1) (new : (0,0) ∉ A) :
    ∃ z ∈ convexHull ℝ (↑B : Set Point), (∀ x ∈ A, orient (0,0) x z ≠ 0) ∧
      raySlope (C.point 2) ≤ raySlope z ∧ raySlope z ≤ raySlope (D.point 0) := by
  classical
  have left := C.mem_half (by decide : (2 : Nat) < 3)
  have right := D.mem_half (by decide : (0 : Nat) < 3)
  rcases lt_or_eq_of_le gap with strict | closed
  · obtain ⟨t,ht,clear⟩ := (Set.Ioo_infinite strict).exists_notMem_finset (A.image raySlope)
    have cPos : 0 < (C.point 2).1 := horiz (0,0) (Finset.mem_insert_self _ _) _ left
    have dPos : 0 < (D.point 0).1 := horiz (0,0) (Finset.mem_insert_self _ _) _ right
    obtain ⟨z,between,pos,eq⟩ := point_on_ray_in_segment (s := 1) (by simpa using cPos) (by simpa using dPos) ht.1 ht.2
    have inB : z ∈ convexHull ℝ (↑B : Set Point) :=
      segment_subset_convexHull left right (openSegment_subset_segment ℝ _ _ between)
    exact ⟨z,inB,slope_generic (by simpa using pos) new (eq.symm ▸ clear),by rw [eq]; exact ht.1.le,
      by rw [eq]; exact ht.2.le⟩
  · exact ⟨C.point 2,subset_convexHull ℝ _ left,fun x hx => cross_general general horiz new hx left,
      le_rfl,closed.le⟩

private theorem some_crossing {A B : Finset Point} {a z : Point}
    (aIn : a ∈ A) (nonempty : B.Nonempty) (C : RootedFour A z) (D : ViewTriangle B a)
    (eligible : D.Eligible (0,0)) (ab : SameSecantSide A B) (ba : SameSecantSide B A)
    (horiz : ∀ x ∈ insert (0,0) A, ∀ y ∈ B, x.1 < y.1) (new : (0,0) ∉ A)
    (general : ES8Final.GeneralPosition (insert (0,0) (A ∪ B)))
    (zIn : z ∈ convexHull ℝ (↑B : Set Point)) (offLines : ∀ x ∈ A, orient (0,0) x z ≠ 0)
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (↑(insert (0,0) (A ∪ B)) : Set Point)) :
    ∃ i, i < 4 ∧ i ≠ C.apex ∧ ∃ k, k < 3 ∧
      orient (0,0) (C.point i) z * orient (0,0) (C.point i) (D.point k) < 0 := by
  by_contra! none
  have sameRay {i k : Nat} (hi : i < 4) (old : i ≠ C.apex) (hk : k < 3) :
      0 < orient (0,0) (C.point i) z * orient (0,0) (C.point i) (D.point k) := by
    have nz := mul_ne_zero (offLines _ (C.old_mem hi old))
      (cross_general general horiz new (C.old_mem hi old) (D.mem_half hk))
    exact (none i hi old k hk).lt_of_ne nz.symm
  have cToD (i j k : Nat) (ij : i < j) (j4 : j < 4) (k3 : k < 3) :
      0 < orient (C.point i) (C.point j) (D.point k) := by
    have i4 := ij.trans j4
    have root := C.rooted i j ij j4
    by_cases ip : i = C.apex
    · subst i
      rw [C.apexPoint] at root ⊢
      exact pos_of_mul_pos_right (sameRay j4 (ne_of_gt ij) k3) root.le
    by_cases jp : j = C.apex
    · subst j
      rw [C.apexPoint,orient_swap_first] at root ⊢
      exact neg_pos.mpr (neg_of_mul_pos_right (sameRay i4 (ne_of_lt ij) k3) (neg_pos.mp root).le)
    have distinct : C.point i ≠ C.point j := fun eq => (ne_of_lt ij) (C.inj i4 j4 eq)
    exact pos_of_mul_pos_left
      (same_secant_on_hull nonempty ab (C.old_mem i4 ip) (C.old_mem j4 jp) distinct
        (subset_convexHull ℝ _ (D.mem_half k3)) zIn) root.le
  have dToC (i j k : Nat) (ij : i < j) (j3 : j < 3) (k4 : k < 4) :
      0 < orient (D.point i) (D.point j) (C.point k) := by
    by_cases kp : k = C.apex
    · rw [kp,C.apexPoint]
      exact eligible i j ij j3
    exact D.same_side aIn ba ij j3 _ (C.old_mem k4 kp)
  apply avoid
  exact convex_of_joined_chains (by decide : 4+3=7) C.cyclic D.cyclic cToD dToC _
    (fun i hi => Finset.insert_subset_insert _ Finset.subset_union_left (C.within i hi))
    (fun i hi => Finset.mem_insert_of_mem (Finset.mem_union_right _ (D.mem_half hi)))

theorem eligible_ray_intervals_overlap {A B : Finset Point} {a : Point}
    (aIn : a ∈ A) (sizeA : A.card = 16)
    (C D : ViewTriangle B a) (eligibleC : C.Eligible (0,0)) (eligibleD : D.Eligible (0,0))
    (horiz : ∀ x ∈ insert (0,0) A, ∀ y ∈ B, x.1 < y.1)
    (ab : SameSecantSide A B) (ba : SameSecantSide B A)
    (general : ES8Final.GeneralPosition (insert (0,0) (A ∪ B))) (new : (0,0) ∉ A)
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (↑(insert (0,0) (A ∪ B)) : Set Point)) :
    raySlope (D.point 0) < raySlope (C.point 2) := by
  by_contra! gap
  obtain ⟨z,zIn,offLines,left,right⟩ := gap_viewpoint C D gap general horiz new
  have bPos (y : Point) (hy : y ∈ B) : 0 < y.1 := horiz (0,0) (Finset.mem_insert_self _ _) y hy
  have zPos := lt_first_on_hull bPos zIn
  have bNonempty : B.Nonempty := ⟨_,C.mem_half (by decide : 0 < 3)⟩
  obtain ⟨F⟩ := rooted_four_from_hull sizeA aIn C horiz ab ba general new avoid zIn offLines
  obtain ⟨i,i4,ip,k,k3,iFlip⟩ := some_crossing aIn bNonempty F C eligibleC ab ba horiz new general zIn offLines avoid
  obtain ⟨j,j4,jp,l,l3,jFlip⟩ := some_crossing aIn bNonempty F D eligibleD ab ba horiz new general zIn offLines avoid
  have leftGap : raySlope (C.point k) < raySlope z := by
    have le : raySlope (C.point k) ≤ raySlope z := by
      rcases (show k ≤ 2 by omega).eq_or_lt with rfl | lt
      · exact left
      exact (eligible_slopes C eligibleC bPos lt (by decide)).le.trans left
    apply lt_of_le_of_ne le
    intro eq
    have noFlip := oriented_same_ray (a := F.point i) (bPos _ (C.mem_half k3)) zPos eq
    rw [mul_comm] at noFlip
    exact (not_lt_of_ge noFlip) iFlip
  have rightGap : raySlope z < raySlope (D.point l) := by
    have le : raySlope z ≤ raySlope (D.point l) := by
      rcases (Nat.zero_le l).eq_or_lt with rfl | lt
      · exact right
      exact right.trans (eligible_slopes D eligibleD bPos lt l3).le
    apply lt_of_le_of_ne le
    intro eq
    have noFlip := oriented_same_ray (a := F.point j) (bPos _ (D.mem_half l3)) zPos eq.symm
    rw [mul_comm] at noFlip
    exact (not_lt_of_ge noFlip) jFlip
  rw [mul_comm] at iFlip
  obtain ⟨w,wBetween,iCross⟩ := crossing_in_open_segment iFlip
  obtain ⟨v,vBetween,jCross⟩ := crossing_in_open_segment jFlip
  obtain ⟨wPos,_,wLeft⟩ := ray_slope_between (bPos _ (C.mem_half k3)) zPos leftGap wBetween
  obtain ⟨vPos,vRight,_⟩ := ray_slope_between zPos (bPos _ (D.mem_half l3)) rightGap vBetween
  have wIn : w ∈ convexHull ℝ (↑B : Set Point) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (C.mem_half k3)) zIn
      (openSegment_subset_segment ℝ _ _ wBetween)
  have vIn : v ∈ convexHull ℝ (↑B : Set Point) :=
    (convex_convexHull ℝ _).segment_subset zIn (subset_convexHull ℝ _ (D.mem_half l3))
      (openSegment_subset_segment ℝ _ _ vBetween)
  have iAhead := lt_first_on_hull (horiz _ (F.within i i4)) wIn
  have jAhead := lt_first_on_hull (horiz _ (F.within j j4)) vIn
  have different : i ≠ j := by
    intro eq
    subst j
    have nz := x_nonzero_of_same_ray (fun eq => ip (F.inj i4 F.apexBound (eq.trans F.apexPoint.symm))) wPos iCross
    have sameW := same_ray_slope nz (ne_of_gt wPos) iCross
    have sameV := same_ray_slope nz (ne_of_gt vPos) jCross
    exact (ne_of_lt (wLeft.trans vRight)) (sameW.symm.trans sameV)
  have oldSides {w : Point} (wIn : w ∈ convexHull ℝ (↑B : Set Point)) {i : Nat}
      (i4 : i < 4) (ip : i ≠ F.apex) (q : Nat) (q4 : q < 4) (qp : q ≠ F.apex) (qi : q ≠ i) :
      0 < orient (F.point i) (F.point q) w * orient (F.point i) (F.point q) z :=
    same_secant_on_hull bNonempty ab (F.old_mem i4 ip) (F.old_mem q4 qp)
      (fun eq => qi (F.inj q4 i4 eq.symm)) wIn zIn
  exact two_crossings_impossible F.cyclic F.apexBound i4 j4 different ip jp F.apexPoint
    zPos wPos vPos iAhead jAhead iCross jCross wLeft vRight F.rooted (oldSides wIn i4 ip) (oldSides vIn j4 jp)

end ES79.MutualAvoidance
