import MutualAvoidance.Interior
import MutualAvoidance.NoSeparatingPair

/-! An arbitrary insertion into two mutually avoiding sixteen-point halves. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Balanced ES79.Viewpoints

private theorem horizontal_no_pair {A B : Finset Point} {p : Point}
    (cfg : InsertionHypotheses A B p) (sep : StrictlySeparated (insert p A) B)
    (none : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ OppositeTo A a b p) : False := by
  classical
  obtain ⟨u,ordered⟩ := sep
  have bNonempty : B.Nonempty := Finset.card_pos.mp (by rw [cfg.sizeB]; decide)
  obtain ⟨b,hb⟩ := bNonempty
  have uNew : u ≠ (0,0) := by
    rintro rfl
    simpa [projection] using ordered p (Finset.mem_insert_self _ _) b hb
  have pos := norm_square_positive uNew
  let f := separatingMap p u
  let A' := A.image f
  let B' := B.image f
  have root : f p = (0,0) := separatingMap_root p u
  have scale := separatingMap_orient p u
  have inj := separatingMap_inj p u pos
  have transformed : InsertionHypotheses A' B' (0,0) := by
    simpa only [root] using cfg.image f inj (separatingMap_hull p u) (ne_of_gt pos) scale
  have horiz (x : Point) (hx : x ∈ insert (0,0) A') (y : Point) (hy : y ∈ B') : x.1 < y.1 := by
    have hx' : x ∈ (insert p A).image f := by rwa [Finset.image_insert,root]
    obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hy
    change projection u (a'-p) < projection u (b'-p)
    rw [projection_sub,projection_sub]
    exact sub_lt_sub_right (ordered a' ha' b' hb') _
  have none' (a : Point) (ha : a ∈ B') (b : Point) (hb : b ∈ B') (ab : a ≠ b) : ¬ OppositeTo A' a b (0,0) := by
    obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
    rw [← root,opposite_to_image_iff f (ne_of_gt pos) scale]
    exact none a' ha' b' hb' (fun eq => ab (congrArg f eq))
  exact transformed.avoid (insertion_without_separating_secants transformed.sizeA transformed.sizeB horiz
    transformed.ab transformed.ba transformed.general (fun h => transformed.fresh (Finset.mem_union_left _ h)) none')

private theorem both_cases_impossible {A B : Finset Point} {p : Point} (cfg : InsertionHypotheses A B p)
    (separated : StrictlySeparated A B)
    (pairA : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ OppositeTo B a b p)
    (pairB : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ OppositeTo A a b p) : False := by
  classical
  have nonA : A.Nonempty := Finset.card_pos.mp (by rw [cfg.sizeA]; decide)
  have nonB : B.Nonempty := Finset.card_pos.mp (by rw [cfg.sizeB]; decide)
  have inside := both_separating_pairs_force_inside cfg.sizeA cfg.sizeB ⟨separated,cfg.ab,cfg.ba⟩
    cfg.general cfg.fresh pairA pairB cfg.avoid
  obtain ⟨a,ha,c,hc,ac,acSep⟩ := pairA
  obtain ⟨b,hb,d,hd,bd,bdSep⟩ := pairB
  have outsideA := outside_hull_of_separating_secant nonA bdSep
  have outsideB := outside_hull_of_separating_secant nonB acSep
  have gpA := general_mono cfg.general (Finset.insert_subset_insert p Finset.subset_union_left)
  have gpB := general_mono cfg.general (Finset.insert_subset_insert p Finset.subset_union_right)
  have sepSmall := augmented_separation_inside_old_hull nonB (by rw [cfg.sizeA]; decide) cfg.ab gpA outsideA
    (by simpa only [Finset.union_comm B A] using inside)
  have sepLarge := separated_symm (augmented_separation_inside_old_hull nonA (by rw [cfg.sizeB]; decide)
    cfg.ba gpB outsideB inside)
  obtain ⟨u,aUnder,bOver⟩ := separator_through_insertion sepSmall sepLarge
  have uNew : u ≠ (0,0) := by
    rintro rfl
    simpa [projection] using aUnder a ha
  have pos := norm_square_positive uNew
  let f := separatingMap p u
  let A' := A.image f
  let B' := B.image f
  have root : f p = (0,0) := separatingMap_root p u
  have scale := separatingMap_orient p u
  have inj := separatingMap_inj p u pos
  have transformed : InsertionHypotheses A' B' (0,0) := by
    simpa only [root] using cfg.image f inj (separatingMap_hull p u) (ne_of_gt pos) scale
  have aNeg (x : Point) (hx : x ∈ A') : x.1 < 0 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    change projection u (q-p) < 0
    rw [projection_sub]
    exact sub_neg.mpr (aUnder q hq)
  have bPos (x : Point) (hx : x ∈ B') : 0 < x.1 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    change 0 < projection u (q-p)
    rw [projection_sub]
    exact sub_pos.mpr (bOver q hq)
  apply shifted_interior_impossible transformed aNeg bPos
  · exact ⟨f a,Finset.mem_image_of_mem _ ha,f c,Finset.mem_image_of_mem _ hc,fun eq => ac (inj eq),
      root ▸ (opposite_to_image_iff f (ne_of_gt pos) scale).mpr acSep⟩
  · exact ⟨f b,Finset.mem_image_of_mem _ hb,f d,Finset.mem_image_of_mem _ hd,fun eq => bd (inj eq),
      root ▸ (opposite_to_image_iff f (ne_of_gt pos) scale).mpr bdSep⟩

/-- Every one-point extension in general position of two mutually avoiding
sixteen-point halves contains a convex heptagon. -/
theorem insertion_into_mutually_avoiding_halves (A B : Finset Point) (p : Point)
    (sizeA : A.card = 16) (sizeB : B.card = 16) (avoidance : MutuallyAvoiding A B)
    (general : ES8Final.GeneralPosition (insert p (A ∪ B))) (fresh : p ∉ A ∪ B) :
    ES7Geometry.HasConvexHeptagon (↑(insert p (A ∪ B)) : Set Point) := by
  by_contra avoid
  let cfg : InsertionHypotheses A B p := ⟨sizeA,sizeB,avoidance.2.1,avoidance.2.2,general,fresh,avoid⟩
  have none (A B : Finset Point) (p : Point) (cfg : InsertionHypotheses A B p)
      (separated : StrictlySeparated A B)
      (noSep : ¬ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ OppositeTo A a b p) : False := by
    have nonempty : A.Nonempty := Finset.card_pos.mp (by rw [cfg.sizeA]; decide)
    have size : 2 ≤ B.card := by rw [cfg.sizeB]; decide
    have freshB : p ∉ B := fun mem => cfg.fresh (Finset.mem_union_right _ mem)
    have noPair (a : Point) (ha : a ∈ B) (b : Point) (hb : b ∈ B) (ab : a ≠ b) : ¬ OppositeTo A a b p :=
      fun sep => noSep ⟨a,ha,b,hb,ab,sep⟩
    exact horizontal_no_pair cfg (separated_symm (augmented_separation_if_no_separating_pair nonempty size
      separated cfg.ba cfg.general freshB noPair)) noPair
  by_cases pairB : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ OppositeTo A a b p
  · by_cases pairA : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ OppositeTo B a b p
    · exact both_cases_impossible cfg avoidance.1 pairA pairB
    · exact none B A p cfg.swap (separated_symm avoidance.1) pairA
  · exact none A B p cfg avoidance.1 pairB

#print axioms insertion_into_mutually_avoiding_halves

end ES79.MutualAvoidance
