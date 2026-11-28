import MutualAvoidance.DisjointRays

/-! A half whose secants all see the insertion on the same side as the
opposite half yields two eligible triangles with separated ray intervals. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating ES79.Balanced

theorem insertion_without_separating_secants {A B : Finset Point}
    (sizeA : A.card = 16) (sizeB : B.card = 16)
    (horiz : ∀ x ∈ insert (0,0) A, ∀ y ∈ B, x.1 < y.1)
    (ab : SameSecantSide A B) (ba : SameSecantSide B A)
    (general : ES8Final.GeneralPosition (insert (0,0) (A ∪ B))) (new : (0,0) ∉ A)
    (none : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ OppositeTo A x y (0,0)) :
    ES7Geometry.HasConvexHeptagon (↑(insert (0,0) (A ∪ B)) : Set Point) := by
  by_contra avoid
  have nonA : A.Nonempty := Finset.card_pos.mp (by rw [sizeA]; decide)
  have nonB : B.Nonempty := Finset.card_pos.mp (by rw [sizeB]; decide)
  obtain ⟨a,ha⟩ := nonA
  obtain ⟨b,hb⟩ := nonB
  have sep : StrictlySeparated A B := ⟨(1,0),fun x hx y hy => by
    simpa [projection] using horiz x (Finset.mem_insert_of_mem hx) y hy⟩
  obtain ⟨⟨_,orderB⟩⟩ := old_orders a ha b hb sep (general_mono general (Finset.subset_insert (0,0) _))
  have bPos (x : Point) (hx : x ∈ B) : 0 < x.1 := horiz (0,0) (Finset.mem_insert_self _ _) x hx
  have oldB : ¬ ES7Geometry.HasConvexHeptagon (↑B : Set Point) := fun found =>
    avoid (ES7Subset.heptagon_mono _ _ (fun _ mem => Finset.mem_insert_of_mem (Finset.mem_union_right _ mem)) found)
  let first := Finset.range 7
  let last := (Finset.range 7).image (·+9)
  have lastCard : last.card = 7 := by
    rw [Finset.card_image_of_injective _ (by intro i j h; exact Nat.add_right_cancel h : Function.Injective (fun n : Nat => n+9)),Finset.card_range]
  obtain ⟨C,cRank⟩ := positive_triple_in_seven orderB first (by simp [first])
    (fun i hi => by have h := Finset.mem_range.mp hi; omega) oldB
  obtain ⟨D,dRank⟩ := positive_triple_in_seven orderB last lastCard.ge
    (fun i hi => by obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi; have := Finset.mem_range.mp hk; omega) oldB
  have positive (i j : Nat) (ij : i < j) (bound : j < B.card) : 0 < orient (orderB.point i) (orderB.point j) (0,0) := by
    have xIn := orderB.mem_old (ij.trans bound)
    have yIn := orderB.mem_old bound
    have xy : orderB.point i ≠ orderB.point j := fun eq => (ne_of_lt ij)
      (orderB.inj (Finset.mem_range.mpr (ij.trans bound)) (Finset.mem_range.mpr bound) eq)
    have pz := general _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ xIn))
      _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ yIn)) (0,0) (Finset.mem_insert_self _ _) xy
      (fun eq => (ne_of_gt (bPos _ yIn)) (congrArg Prod.fst eq)) (fun eq => (ne_of_gt (bPos _ xIn)) (congrArg Prod.fst eq))
    exact pos_of_mul_pos_right (side_of_nonseparating_secant ba xIn yIn xy ha pz (none _ xIn _ yIn xy))
      (orderB.turns i j ij bound).le
  have eligible (Q : RankedChain orderB 3) : Q.asTriangle.Eligible (0,0) := by
    intro i j ij j3
    change 0 < orient (Q.point i) (Q.point j) (0,0)
    rw [Q.point_eq (ij.trans j3),Q.point_eq j3]
    exact positive _ _ (Q.increasing ij) (Q.in_range _)
  have firstBefore : C.rank (2 : Fin 3) < D.rank (0 : Fin 3) := by
    have low := Finset.mem_range.mp (cRank 2)
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp (dRank 0)
    omega
  have gap : raySlope (C.point 2) < raySlope (D.point 0) := by
    apply (ray_after (bPos _ (C.mem_half (by decide))) (bPos _ (D.mem_half (by decide)))).mpr
    rw [orient_rotate (0,0),C.point_eq (by decide : (2:Nat)<3),D.point_eq (by decide : (0:Nat)<3)]
    exact positive _ _ firstBefore (D.in_range _)
  have overlap := eligible_ray_intervals_overlap ha sizeA C.asTriangle D.asTriangle (eligible C) (eligible D)
    horiz ab ba general new avoid
  exact (lt_asymm gap) overlap

end ES79.MutualAvoidance
