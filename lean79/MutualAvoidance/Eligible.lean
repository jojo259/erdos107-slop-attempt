import MutualAvoidance.Triangles
import MutualAvoidance.InsertionGeometry
import ES7Subset

/-! The two-viewpoint theorem supplies a mixed hexagon when both halves
have a secant that separates the inserted point from the opposite half. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating ES79.Balanced ES79.Viewpoints

private theorem radial_turn_at {A B : Finset Point} {b : Point} (order : RootedOrder A b)
    (bIn : b ∈ B) (same : SameSecantSide A B) {i j : Nat} (ij : i < j) (hj : j < A.card)
    {q : Point} (hq : q ∈ B) : 0 < orient (order.point i) (order.point j) q := by
  have hi := ij.trans hj
  have diff : order.point i ≠ order.point j := fun eq => (ne_of_lt ij)
    (order.inj (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) eq)
  exact pos_of_mul_pos_left (same _ (order.mem_old hi) _ (order.mem_old hj) diff q hq b bIn)
    (order.turns i j ij hj).le

theorem ranked_chain_of_rooted_convex {A B : Finset Point} {b q : Point}
    (order : RootedOrder A b) (bIn : b ∈ B) (qIn : q ∈ B) (same : SameSecantSide A B)
    (qNew : q ∉ A) (T : Finset Point) (sub : T ⊆ A) (n : Nat) (size : T.card = n)
    {W : Set Point} (contains : (↑T : Set Point) ⊆ W) (hasRoot : q ∈ W) (convex : ConvexPosition W) :
    ∃ C : RankedChain order n, ∀ i, i < n → C.point i ∈ T := by
  classical
  let D := (Finset.range A.card).filter (fun i => order.point i ∈ T)
  have old {i : Nat} (hi : i ∈ D) : i < A.card := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have inT {i : Nat} (hi : i ∈ D) : order.point i ∈ T := (Finset.mem_filter.mp hi).2
  have cover : D.image order.point = T := by
    ext t
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact inT hi
    · intro h
      obtain ⟨i,hi,rfl⟩ := order.index_old (sub h)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h⟩)
  have cardD : D.card = n := by
    rw [← size,← cover,Finset.card_image_of_injOn]
    exact fun _ hi _ hj eq => order.inj (Finset.mem_range.mpr (old hi)) (Finset.mem_range.mpr (old hj)) eq
  have positive (i : Nat) (hi : i ∈ D) (j : Nat) (hj : j ∈ D) (k : Nat) (hk : k ∈ D)
      (ij : i < j) (jk : j < k) : 0 < orient (order.point i) (order.point j) (order.point k) := by
    have ik := ij.trans jk
    have distinct {a b : Nat} (ha : a ∈ D) (hb : b ∈ D) (ab : a ≠ b) : order.point a ≠ order.point b :=
      fun eq => ab (order.inj (Finset.mem_range.mpr (old ha)) (Finset.mem_range.mpr (old hb)) eq)
    have new {v : Nat} (hv : v ∈ D) : order.point v ≠ q := fun eq => qNew (eq ▸ sub (inT hv))
    have nz := order.packets.general i (Finset.mem_range.mpr (old hi)) j (Finset.mem_range.mpr (old hj))
      k (Finset.mem_range.mpr (old hk)) (ne_of_lt ij) (ne_of_lt ik) (ne_of_lt jk)
    rcases lt_or_gt_of_ne nz with negative | positive
    · exfalso
      have first := radial_turn_at order bIn same ij (old hj) qIn
      have second := radial_turn_at order bIn same ik (old hk) qIn
      have third := radial_turn_at order bIn same jk (old hk) qIn
      have odd : quadProduct (order.point i) (order.point j) (order.point k) q < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos negative first) second) third
      exact not_convex_position_of_negative_quad W (contains (inT hi)) (contains (inT hj)) (contains (inT hk)) hasRoot
        (distinct hi hj (ne_of_lt ij)) (distinct hi hk (ne_of_lt ik)) (new hi)
        (distinct hj hk (ne_of_lt jk)) (new hj) (new hk) odd convex
    · exact positive
  obtain ⟨C,inside⟩ := chain_from_labels order D n cardD (fun _ h => old h) positive
  exact ⟨C,fun i hi => by rw [C.point_eq hi]; exact inT (inside _)⟩

theorem no_rooted_five {A B : Finset Point} {a b q : Point}
    (orderA : RootedOrder A b) (orderB : RootedOrder B a)
    (aIn : a ∈ A) (bIn : b ∈ B) (qIn : q ∈ B) (qNew : q ∉ A)
    (avoidAB : ¬ ES7Geometry.HasConvexHeptagon (↑(A ∪ B) : Set Point))
    (ab : SameSecantSide A B) (ba : SameSecantSide B A) (positiveB : RankedChain orderB 3) :
    ¬ HasRootedPolygon 5 q (↑A : Set Point) := by
  intro existsFive
  obtain ⟨P,size,root,inside,convex⟩ := existsFive
  let T := P.erase q
  have tSize : T.card = 4 := by rw [Finset.card_erase_of_mem root,size]
  have sub : T ⊆ A := by
    intro x hx
    have old := Finset.mem_of_mem_erase hx
    exact (Set.mem_insert_iff.mp (inside old)).resolve_left (Finset.ne_of_mem_erase hx)
  obtain ⟨positiveA,_⟩ := ranked_chain_of_rooted_convex orderA bIn qIn ab qNew T sub 4 tSize
    (fun x hx => Finset.mem_of_mem_erase hx) root convex
  apply avoidAB
  exact convex_of_joined_chains (by decide : 4+3=7) positiveA.cyclic positiveB.cyclic
    (fun i j k ij hj hk => positiveA.same_side bIn ab ij hj _ (positiveB.mem_half hk))
    (fun i j k ij hj hk => positiveB.same_side aIn ba ij hj _ (positiveA.mem_half hk)) _
    (fun i hi => Finset.mem_union_left _ (positiveA.mem_half hi))
    (fun i hi => Finset.mem_union_right _ (positiveB.mem_half hi))

theorem eligible_from_two_viewpoints {A B : Finset Point} {a b x y : Point} (p : Point)
    (orderA : RootedOrder A b) (orderB : RootedOrder B a)
    (aIn : a ∈ A) (bIn : b ∈ B) (xIn : x ∈ B) (_ : y ∈ B) (_ : x ≠ y)
    (xNew : x ∉ A) (size : 16 = A.card) (avoidance : MutuallyAvoiding A B)
    (general : ES8Final.GeneralPosition (insert p (A ∪ B)))
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (↑(insert p (A ∪ B)) : Set Point)) (positiveB : RankedChain orderB 3)
    (separates : OppositeTo A x y p) : ∃ c : RankedChain orderA 3, c.Eligible p := by
  have avoidOld : ¬ ES7Geometry.HasConvexHeptagon (↑(A ∪ B) : Set Point) := fun old =>
    avoid (ES7Subset.heptagon_mono _ _ (fun _ h => Finset.mem_insert_of_mem h) old)
  have avoidA : ¬ HasConvexPolygon 7 (↑(insert p A) : Set Point) := fun found => by
    apply avoid
    obtain ⟨H,card,inside,convex⟩ := found
    exact ⟨H,card,inside.trans (Finset.coe_subset.mpr (Finset.insert_subset_insert _ (Finset.subset_union_left))),convex⟩
  have gp : ES8Final.GeneralPosition (insert x (insert p A)) := general_mono general (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | in'
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ xIn)
    rcases Finset.mem_insert.mp in' with rfl | inA
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ inA))
  have normal : ∃ u : Point, (∀ z ∈ A, 0 < projection u (z-x)) ∧ projection u (p-x) < 0 := by
    let u : Point := (-(y.2-x.2),y.1-x.1)
    have align (z : Point) : projection u (z-x) = orient x y z := by
      simp only [projection,u,Prod.fst_sub,Prod.snd_sub,orient]
      ring
    rcases mul_neg_iff.mp (separates a aIn) with ⟨pos,neg⟩ | ⟨neg,pos⟩
    · refine ⟨u,fun z hz => ?_,by rwa [align]⟩
      rw [align]
      exact pos_of_mul_neg_left (separates z hz) neg.le
    · refine ⟨-u,fun z hz => ?_,?_⟩
      · rw [projection_neg,align]
        exact neg_pos.mpr (neg_of_mul_neg_left (separates z hz) pos.le)
      · rw [projection_neg,align]
        exact neg_lt_zero.mpr pos
  obtain ⟨u,oneSide,otherSide⟩ := normal
  have notFive := no_rooted_five orderA orderB aIn bIn xIn xNew avoidOld avoidance.2.1 avoidance.2.2 positiveB
  have both := triangle_seen_from_two_points 7 (by decide) A x p u (by rw [← size]; decide)
    oneSide otherSide gp notFive avoidA
  obtain ⟨T,sub,card,withX,_,pairs⟩ := both
  obtain ⟨C,inside⟩ := ranked_chain_of_rooted_convex orderA bIn xIn avoidance.2.1 xNew T sub 3 card
    (fun _ h => Finset.mem_insert_of_mem h) (Finset.mem_insert_self _ _) withX
  refine ⟨C,fun i j ij hj => ?_⟩
  have ih := ij.trans hj
  have distinct : C.point i ≠ C.point j := by
    rw [C.point_eq ih,C.point_eq hj]
    intro eq
    exact (ne_of_lt (C.increasing (show (⟨i,ih⟩ : Fin 3) < ⟨j,hj⟩ from ij)))
      (orderA.inj (Finset.mem_range.mpr (C.in_range _)) (Finset.mem_range.mpr (C.in_range _)) eq)
  exact pos_of_mul_pos_right (pairs _ (inside i ih) _ (inside j hj) distinct)
    (C.same_side bIn avoidance.2.1 ij hj x xIn).le

theorem inside_of_eligible_pair {A B : Finset Point} {a b p : Point}
    (aIn : a ∈ A) (bIn : b ∈ B)
    (ab : SameSecantSide A B) (ba : SameSecantSide B A)
    (general : ES8Final.GeneralPosition (insert p (A ∪ B))) (pNew : p ∉ A ∪ B)
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (↑(insert p (A ∪ B)) : Set Point))
    (C : ViewTriangle A b) (D : ViewTriangle B a) (pA : C.Eligible p) (pB : D.Eligible p) :
    p ∈ convexHull ℝ ((C.point '' {i | i < 3}) ∪ (D.point '' {i | i < 3})) := by
  let f (i : Nat) := if i = 6 then p else joinPoints 3 C.point D.point i
  have atP : f 6 = p := if_pos rfl
  have old (i : Nat) (bound : i < 6) : f i = joinPoints 3 C.point D.point i := if_neg (by omega)
  have oldIn (i : Nat) (bound : i < 6) : f i ∈ A ∪ B := by
    rw [old i bound]
    by_cases left : i < 3
    · exact Finset.mem_union_left _ (by simpa [joinPoints,left] using C.mem_half left)
    · exact Finset.mem_union_right _ (by simpa [joinPoints,left] using D.mem_half (show i-3 < 3 by omega))
  have newIn (i : Nat) (bound : i < 7) : f i ∈ insert p (A ∪ B) := by
    by_cases oldBound : i < 6
    · exact Finset.mem_insert_of_mem (oldIn i oldBound)
    rw [show i = 6 by omega,atP]
    exact Finset.mem_insert_self _ _
  have oldCyclic : CyclicPositive 6 f := by
    intro i j k ij jk bound
    rw [old i (ij.trans (jk.trans bound)),old j (jk.trans bound),old k bound]
    exact positive_joinPoints C.cyclic D.cyclic
      (fun a b c ab hb hc => C.same_side bIn ‹SameSecantSide A B› ab hb _ (D.mem_half hc))
      (fun a b c ab hb hc => D.same_side aIn ba ab hb _ (C.mem_half hc)) i j k ij jk bound
  have eligible (i j : Nat) (ij : i < j) (bound : j < 6) (sameBlock : j < 3 ∨ 3 ≤ i) :
      0 < orient (f i) (f j) (f 6) := by
    rw [old i (ij.trans bound),old j bound,atP]
    rcases sameBlock with left | right
    · simpa only [joinPoints,if_pos (ij.trans left),if_pos left] using pA i j ij left
    · have ti : ¬ i < 3 := by omega
      have tj : ¬ j < 3 := by omega
      simpa only [joinPoints,if_neg ti,if_neg tj] using pB (i-3) (j-3) (by omega) (by omega)
  have inj (i j : Nat) (hi : i < 7) (hj : j < 7) (same : f i = f j) : i = j := by
    rcases lt_trichotomy i j with smaller | equal | greater
    · by_cases jOld : j < 6
      · exact False.elim (cyclic_points_distinct 6 (by decide) f oldCyclic i j (smaller.trans jOld) jOld smaller same)
      have jeq : j = 6 := by omega
      have iIn := oldIn i (by omega)
      rw [jeq,atP] at same
      exact False.elim (pNew (same ▸ iIn))
    · exact equal
    by_cases iOld : i < 6
    · exact False.elim (cyclic_points_distinct 6 (by decide) f oldCyclic j i (greater.trans iOld) iOld greater same.symm)
    have ieq : i = 6 := by omega
    have jIn := oldIn j (by omega)
    rw [ieq,atP] at same
    exact False.elim (pNew (same.symm ▸ jIn))
  have gp (i j k : Nat) (hi : i < 7) (hj : j < 7) (hk : k < 7)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : orient (f i) (f j) (f k) ≠ 0 :=
    general _ (newIn i hi) _ (newIn j hj) _ (newIn k hk) (fun eq => ij (inj i j hi hj eq))
      (fun eq => jk (inj j k hj hk eq)) (fun eq => ik (inj i k hi hk eq))
  rcases eligible_hexagon_insertion f oldCyclic eligible gp inj with inside | found
  · rw [atP] at inside
    apply convexHull_mono _ inside
    rintro x ⟨i,hi,rfl⟩
    have i6 : i < 6 := hi
    rw [old i i6]
    by_cases left : i < 3
    · exact Or.inl ⟨i,left,(if_pos left).symm⟩
    · exact Or.inr ⟨i-3,by change i-3 < 3; omega,(if_neg left).symm⟩
  exfalso
  apply avoid (ES7Subset.heptagon_mono _ _ _ found)
  rintro x ⟨i,hi,rfl⟩
  exact newIn i hi

theorem eligible_pair_from_separating_secants {A B : Finset Point} {p : Point}
    (sizeA : A.card = 16) (sizeB : B.card = 16) (avoidance : MutuallyAvoiding A B)
    (general : ES8Final.GeneralPosition (insert p (A ∪ B)))
    (pairA : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ OppositeTo B x y p)
    (pairB : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ OppositeTo A x y p)
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (↑(insert p (A ∪ B)) : Set Point)) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ (orderA : RootedOrder A b) (orderB : RootedOrder B a),
      ∃ C : RankedChain orderA 3, ∃ D : RankedChain orderB 3, C.Eligible p ∧ D.Eligible p := by
  have nonemptyA : A.Nonempty := Finset.card_pos.mp (by rw [sizeA]; decide)
  have nonemptyB : B.Nonempty := Finset.card_pos.mp (by rw [sizeB]; decide)
  obtain ⟨a,ha⟩ := nonemptyA
  obtain ⟨b,hb⟩ := nonemptyB
  have generalOld := general_mono general (Finset.subset_insert p _)
  obtain ⟨⟨orderA,orderB⟩⟩ := old_orders a ha b hb avoidance.1 generalOld
  have avoidA : ¬ ES7Geometry.HasConvexHeptagon (↑A : Set Point) := fun found => avoid
    (ES7Subset.heptagon_mono _ _ (fun _ m => Finset.mem_insert_of_mem (Finset.mem_union_left _ m)) found)
  have avoidB : ¬ ES7Geometry.HasConvexHeptagon (↑B : Set Point) := fun found => avoid
    (ES7Subset.heptagon_mono _ _ (fun _ m => Finset.mem_insert_of_mem (Finset.mem_union_right _ m)) found)
  obtain ⟨triangleA,_⟩ := positive_triple_in_seven orderA (Finset.range 7) (by simp)
    (fun i hi => by have h := Finset.mem_range.mp hi; omega) avoidA
  obtain ⟨triangleB,_⟩ := positive_triple_in_seven orderB (Finset.range 7) (by simp)
    (fun i hi => by have h := Finset.mem_range.mp hi; omega) avoidB
  obtain ⟨x,hx,y,hy,xy,oppositeB⟩ := pairB
  obtain ⟨s,hs,t,ht,st,oppositeA⟩ := pairA
  have disjoint : Disjoint A B := by
    obtain ⟨u,gap⟩ := avoidance.1
    exact Finset.disjoint_left.mpr (fun z inA inB => (lt_irrefl _) (gap z inA z inB))
  have xNew : x ∉ A := fun inA => Finset.disjoint_left.mp disjoint inA hx
  have sNew : s ∉ B := fun inB => Finset.disjoint_left.mp disjoint hs inB
  obtain ⟨C,hC⟩ := eligible_from_two_viewpoints p orderA orderB ha hb hx hy xy xNew sizeA.symm avoidance
    general avoid triangleB oppositeB
  have mutualFlip : MutuallyAvoiding B A := ⟨separated_symm avoidance.1,avoidance.2.2,avoidance.2.1⟩
  obtain ⟨D,hD⟩ := eligible_from_two_viewpoints p orderB orderA hb ha hs ht st sNew sizeB.symm mutualFlip
    (by simpa only [Finset.union_comm B A] using general) (by simpa only [Finset.union_comm B A] using avoid)
    triangleA oppositeA
  exact ⟨a,ha,b,hb,orderA,orderB,C,D,hC,hD⟩

theorem both_separating_pairs_force_inside {A B : Finset Point} {p : Point}
    (sizeA : A.card = 16) (sizeB : B.card = 16) (avoidance : MutuallyAvoiding A B)
    (general : ES8Final.GeneralPosition (insert p (A ∪ B))) (pNew : p ∉ A ∪ B)
    (pairA : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ OppositeTo B x y p)
    (pairB : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ OppositeTo A x y p)
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (↑(insert p (A ∪ B)) : Set Point)) :
    p ∈ convexHull ℝ (↑(A ∪ B) : Set Point) := by
  obtain ⟨a,ha,b,hb,orderA,orderB,C,D,hC,hD⟩ :=
    eligible_pair_from_separating_secants sizeA sizeB avoidance general pairA pairB avoid
  apply convexHull_mono _ (inside_of_eligible_pair ha hb avoidance.2.1 avoidance.2.2 general pNew avoid C.asTriangle D.asTriangle hC hD)
  rintro x (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
  · exact Finset.mem_union_left _ (C.mem_half hi)
  · exact Finset.mem_union_right _ (D.mem_half hi)

theorem exterior_insertion_with_two_separating_pairs {A B : Finset Point} {p : Point}
    (sizeA : A.card = 16) (sizeB : B.card = 16) (avoidance : MutuallyAvoiding A B)
    (general : ES8Final.GeneralPosition (insert p (A ∪ B))) (pNew : p ∉ A ∪ B)
    (pairA : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ OppositeTo B x y p)
    (pairB : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ OppositeTo A x y p)
    (outside : p ∉ convexHull ℝ (↑(A ∪ B) : Set Point)) :
    ES7Geometry.HasConvexHeptagon (↑(insert p (A ∪ B)) : Set Point) := by
  by_contra avoid
  exact outside (both_separating_pairs_force_inside sizeA sizeB avoidance general pNew pairA pairB avoid)

#print axioms exterior_insertion_with_two_separating_pairs

end ES79.MutualAvoidance
