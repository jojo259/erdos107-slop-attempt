import MutualAvoidance.DisjointRays
import MutualAvoidance.ImageSigns

/-! A ray meets every eligible triangle in the first half and the
chosen eligible triangle in the second half. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating ES79.Viewpoints

theorem eligible_slopes_left {A : Finset Point} {b : Point}
    (C : ViewTriangle A b) (eligible : C.Eligible (0,0)) (negative : ∀ x ∈ A, x.1 < 0)
    {i j : Nat} (ij : i < j) (j3 : j < 3) : raySlope (C.point i) < raySlope (C.point j) := by
  apply (ray_after_left (negative _ (C.mem_half (ij.trans j3))) (negative _ (C.mem_half j3))).mpr
  rw [orient_rotate (0,0) (C.point i) (C.point j)]
  exact eligible i j ij j3

private theorem raySlope_neg (x : Point) : raySlope (-x) = raySlope x := by
  simp [raySlope,Prod.fst_neg,Prod.snd_neg]

theorem left_intervals_overlap {A B : Finset Point} {b : Point} (bIn : b ∈ B)
    (cfg : InsertionHypotheses A B (0,0)) (aNeg : ∀ x ∈ A, x.1 < 0) (bPos : ∀ x ∈ B, 0 < x.1)
    (C D : ViewTriangle A b) (cGood : C.Eligible (0,0)) (dGood : D.Eligible (0,0)) :
    raySlope (D.point 0) < raySlope (C.point 2) := by
  classical
  let A' := B.image Neg.neg
  let B' := A.image Neg.neg
  have det (x y z : Point) : orient (-x) (-y) (-z) = (1 : ℝ)*orient x y z := by
    rw [ViewTriangle.orient_negated,one_mul]
  have negated : InsertionHypotheses A' B' (0,0) := by
    have origin : -(0,0) = ((0,0) : Point) := by simp
    simpa only [origin] using cfg.swap.image Neg.neg neg_injective neg_mapsHull one_ne_zero det
  have apos (x : Point) (hx : x ∈ A') : x.1 < 0 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact neg_lt_zero.mpr (bPos _ hy)
  have bneg (x : Point) (hx : x ∈ B') : 0 < x.1 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact neg_pos.mpr (aNeg _ hy)
  have horiz (x : Point) (hx : x ∈ insert (0,0) A') (y : Point) (hy : y ∈ B') : x.1 < y.1 := by
    rcases Finset.mem_insert.mp hx with rfl | old
    · exact bneg y hy
    exact (apos x old).trans (bneg y hy)
  have fresh : (0,0) ∉ A' := fun yes => negated.fresh (Finset.mem_union_left _ yes)
  have preserve (T : ViewTriangle A b) (hh : T.Eligible (0,0)) : T.negated.Eligible (0,0) := by
    intro i j ij j3
    change 0 < orient (-T.point i) (-T.point j) (0,0)
    have eq : -(0,0) = ((0,0) : Point) := by simp
    rw [← eq,ViewTriangle.orient_negated]
    exact hh i j ij j3
  have overlap := eligible_ray_intervals_overlap (Finset.mem_image_of_mem Neg.neg bIn) negated.sizeA
    C.negated D.negated (preserve C cGood) (preserve D dGood) horiz negated.ab negated.ba
    negated.general fresh negated.avoid
  change raySlope (-D.point 0) < raySlope (-C.point 2) at overlap
  simpa only [raySlope_neg] using overlap

private theorem slope_test {x : Point} (nz : x.1 ≠ 0) (t : ℝ) :
    orient (0,0) (1,t) x = x.1*(raySlope x-t) := by
  have coords : x.2 = x.1 * raySlope x := by rw [raySlope,mul_comm,div_mul_cancel₀ _ nz]
  unfold orient
  dsimp
  linarith only [coords]

theorem mixed_intervals_overlap {A B : Finset Point} {a b : Point}
    (aIn : a ∈ A) (bIn : b ∈ B) (cfg : InsertionHypotheses A B (0,0))
    (aNeg : ∀ x ∈ A, x.1 < 0) (bPos : ∀ x ∈ B, 0 < x.1)
    (C : ViewTriangle A b) (D : ViewTriangle B a) (cGood : C.Eligible (0,0)) (dGood : D.Eligible (0,0)) :
    raySlope (C.point 0) < raySlope (D.point 2) ∧ raySlope (D.point 0) < raySlope (C.point 2) := by
  have inside := inside_of_eligible_pair aIn bIn cfg.ab cfg.ba cfg.general cfg.fresh cfg.avoid C D cGood dGood
  have noncoincident {x y : Point} (hx : x ∈ A) (hy : y ∈ B) : raySlope x ≠ raySlope y := by
    intro equal
    have xNeg := aNeg x hx
    have yPos := bPos y hy
    apply cfg.general (0,0) (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
      y (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy))
      (fun eq => (ne_of_lt xNeg) (congrArg Prod.fst eq).symm)
      (fun eq => (ne_of_lt (xNeg.trans yPos)) (congrArg Prod.fst eq))
      (fun eq => (ne_of_gt yPos) (congrArg Prod.fst eq).symm)
    rw [ray_orient (ne_of_lt xNeg) (ne_of_gt yPos),equal,sub_self,mul_zero]
  have ls {i j : Nat} (ij : i < j) (j3 : j < 3) := eligible_slopes_left C cGood aNeg ij j3
  have rs {i j : Nat} (ij : i < j) (j3 : j < 3) := eligible_slopes D dGood bPos ij j3
  have low (c : Nat → Point) (mono : ∀ i j, i < j → j < 3 → raySlope (c i) < raySlope (c j))
      {i : Nat} (i3 : i < 3) : raySlope (c 0) ≤ raySlope (c i) := by
    rcases (Nat.zero_le i).eq_or_lt with rfl | lt
    · rfl
    exact (mono _ _ lt i3).le
  have high (c : Nat → Point) (mono : ∀ i j, i < j → j < 3 → raySlope (c i) < raySlope (c j))
      {i : Nat} (i3 : i < 3) : raySlope (c i) ≤ raySlope (c 2) := by
    rcases (show i ≤ 2 by omega).eq_or_lt with rfl | lt
    · rfl
    exact (mono _ _ lt (by decide)).le
  constructor
  · by_contra! no
    have gap := lt_of_le_of_ne no (Ne.symm (noncoincident (C.mem_half (by decide : 0<3)) (D.mem_half (by decide : 2<3))))
    obtain ⟨t,dt,tc⟩ := exists_between gap
    have all : ∀ z ∈ (C.point '' {i | i < 3}) ∪ (D.point '' {i | i < 3}), 0 < orient (1,t) (0,0) z := by
      rintro _ (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
      · have x := aNeg _ (C.mem_half hi)
        rw [orient_swap_first,slope_test (ne_of_lt x)]
        exact neg_pos.mpr (mul_neg_of_neg_of_pos x (sub_pos.mpr (tc.trans_le (low _ (fun _ _ => ls) hi))))
      · have x := bPos _ (D.mem_half hi)
        rw [orient_swap_first,slope_test (ne_of_gt x)]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg x (sub_neg.mpr ((high _ (fun _ _ => rs) hi).trans_lt dt)))
    have atZero := positive_secant_on_hull all inside
    simp [orient] at atZero
  · by_contra! no
    have gap := lt_of_le_of_ne no (noncoincident (C.mem_half (by decide : 2<3)) (D.mem_half (by decide : 0<3)))
    obtain ⟨t,ct,td⟩ := exists_between gap
    have all : ∀ z ∈ (C.point '' {i | i < 3}) ∪ (D.point '' {i | i < 3}), 0 < orient (0,0) (1,t) z := by
      rintro _ (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
      · have x := aNeg _ (C.mem_half hi)
        rw [slope_test (ne_of_lt x)]
        exact mul_pos_of_neg_of_neg x (sub_neg.mpr ((high _ (fun _ _ => ls) hi).trans_lt ct))
      · have x := bPos _ (D.mem_half hi)
        rw [slope_test (ne_of_gt x)]
        exact mul_pos x (sub_pos.mpr (td.trans_le (low _ (fun _ _ => rs) hi)))
    have atZero := positive_secant_on_hull all inside
    simp [orient] at atZero

theorem common_eligible_ray {A B : Finset Point} {a b : Point}
    (aIn : a ∈ A) (bIn : b ∈ B) (cfg : InsertionHypotheses A B (0,0))
    (aNeg : ∀ x ∈ A, x.1 < 0) (bPos : ∀ x ∈ B, 0 < x.1)
    (D : ViewTriangle B a) (dGood : D.Eligible (0,0)) :
    ∃ t : ℝ, raySlope (D.point 0) < t ∧ t < raySlope (D.point 2) ∧ t ∉ A.image raySlope ∧
      ∀ C : ViewTriangle A b, C.Eligible (0,0) → raySlope (C.point 0) < t ∧ t < raySlope (C.point 2) := by
  classical
  let Left := (A.filter (fun x => ∃ C : ViewTriangle A b, C.Eligible (0,0) ∧ C.point 0 = x)).image raySlope
  let Right := (A.filter (fun x => ∃ C : ViewTriangle A b, C.Eligible (0,0) ∧ C.point 2 = x)).image raySlope
  let lo := insert (raySlope (D.point 0)) Left
  let hi := insert (raySlope (D.point 2)) Right
  have nonemptyL : lo.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have nonemptyR : hi.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have leftOf {x : ℝ} (mem : x ∈ Left) : ∃ C : ViewTriangle A b, C.Eligible (0,0) ∧ raySlope (C.point 0) = x := by
    obtain ⟨pt,hpt,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨C,cGood,eq⟩ := (Finset.mem_filter.mp hpt).2
    exact ⟨C,cGood,congrArg raySlope eq⟩
  have rightOf {x : ℝ} (mem : x ∈ Right) : ∃ C : ViewTriangle A b, C.Eligible (0,0) ∧ raySlope (C.point 2) = x := by
    obtain ⟨pt,hpt,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨C,cGood,eq⟩ := (Finset.mem_filter.mp hpt).2
    exact ⟨C,cGood,congrArg raySlope eq⟩
  have apart (x : ℝ) (hx : x ∈ lo) (y : ℝ) (hy : y ∈ hi) : x < y := by
    rcases Finset.mem_insert.mp hx with rfl | inL
    · rcases Finset.mem_insert.mp hy with rfl | inR
      · exact eligible_slopes D dGood bPos (by decide : (0:Nat) < 2) (by decide)
      obtain ⟨C,cGood,rfl⟩ := rightOf inR
      exact (mixed_intervals_overlap aIn bIn cfg aNeg bPos C D cGood dGood).2
    obtain ⟨C,cGood,rfl⟩ := leftOf inL
    rcases Finset.mem_insert.mp hy with rfl | inR
    · exact (mixed_intervals_overlap aIn bIn cfg aNeg bPos C D cGood dGood).1
    obtain ⟨C',cGood',rfl⟩ := rightOf inR
    exact left_intervals_overlap bIn cfg aNeg bPos C' C cGood' cGood
  let lower := lo.max' nonemptyL
  let upper := hi.min' nonemptyR
  have valid : lower < upper := apart _ (lo.max'_mem _) _ (hi.min'_mem _)
  obtain ⟨t,ht,fresh⟩ := (Set.Ioo_infinite valid).exists_notMem_finset (A.image raySlope)
  have tL {x : ℝ} (hx : x ∈ lo) : x < t := (lo.le_max' _ hx).trans_lt ht.1
  have tR {x : ℝ} (hx : x ∈ hi) : t < x := ht.2.trans_le (hi.min'_le _ hx)
  refine ⟨t,tL (Finset.mem_insert_self _ _),tR (Finset.mem_insert_self _ _),fresh,?_⟩
  intro C cGood
  constructor
  · apply tL (Finset.mem_insert_of_mem _)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨C.mem_half (by decide),C,cGood,rfl⟩)
  · apply tR (Finset.mem_insert_of_mem _)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨C.mem_half (by decide),C,cGood,rfl⟩)

end ES79.MutualAvoidance
