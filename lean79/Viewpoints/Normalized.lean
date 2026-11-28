import Viewpoints.RadialRanks

/-! The two-viewpoint theorem in coordinates in which the separating
line is vertical and the first viewpoint is the origin. -/
namespace ES79.Viewpoints

open ES8Geometry ES79.Alternating

def TriangleForBoth (A : Finset Point) (b p : Point) : Prop :=
  ∃ T : Finset Point, T ⊆ A ∧ T.card = 3 ∧
    ConvexPosition (↑(insert b T) : Set Point) ∧ ConvexPosition (↑(insert p T) : Set Point) ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 0 < orient x y b * orient x y p

def AllBadRight (A : Finset Point) (q : Point) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, (viewProject a).1 < (viewProject b).1 →
    0 < orient (viewProject a) (viewProject b) (viewProject q) → (viewProject q).1 < (viewProject a).1

def AllBadLeft (A : Finset Point) (q : Point) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, (viewProject a).1 < (viewProject b).1 →
    0 < orient (viewProject a) (viewProject b) (viewProject q) → (viewProject b).1 < (viewProject q).1

private theorem ordered_quad_turns {p : Nat → Point} {a b c d : Nat}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (abc : 0 < orient (p a) (p b) (p c)) (abd : 0 < orient (p a) (p b) (p d))
    (acd : 0 < orient (p a) (p c) (p d)) (bcd : 0 < orient (p b) (p c) (p d)) :
    ∀ i ∈ ({a,b,c,d} : Finset Nat), ∀ j ∈ ({a,b,c,d} : Finset Nat), ∀ k ∈ ({a,b,c,d} : Finset Nat),
      i < j → j < k → 0 < orient (p i) (p j) (p k) := by
  intro i hi j hj k hk ij jk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj hk
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl|rfl <;> first | assumption | omega

theorem RadialRanking.no_old_four {A : Finset Point} {q : Point} (rank : RadialRanking A q)
    (positive : ∀ a ∈ A, 0 < a.1)
    (general : ES8Final.GeneralPosition (insert (0,0) (insert q A)))
    (noFive : ¬ HasRootedPolygon 5 (0,0) (↑A : Set Point)) :
    ¬ HasPositiveFour rank.point (Finset.range A.card) := by
  rintro ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,abc,abd,acd,bcd⟩
  let C : Finset Nat := {a,b,c,d}
  have card : C.card = 4 := by
    simp [C,ne_of_lt ab,ne_of_lt bc,ne_of_lt cd,ne_of_lt (ab.trans bc),ne_of_lt (bc.trans cd),
      ne_of_lt (ab.trans (bc.trans cd))]
  have old (i : Nat) (hi : i ∈ C) : i ∈ Finset.range A.card := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption
  have inA (i : Nat) (hi : i ∈ C) : rank.point i ∈ A := rank.old_in (old i hi)
  have rootNew : (0,0) ∉ A := fun h => by simpa using positive (0,0) h
  have gp : ES8Final.GeneralPosition (insert (0,0) A) := by
    intro x hx y hy z hz xy yz xz
    have incl : insert (0,0) A ⊆ insert (0,0) (insert q A) := Finset.insert_subset_insert _ (Finset.subset_insert _ _)
    exact general x (incl hx) y (incl hy) z (incl hz) xy yz xz
  have fresh : A.card ∉ C := fun yes => (lt_irrefl _) (Finset.mem_range.mp (old _ yes))
  have rootPairs (i : Nat) (hi : i ∈ C) (j : Nat) (hj : j ∈ C) (ij : i < j) :
      0 < orient (rank.point i) (rank.point j) (0,0) :=
    root_turn_of_radial_order (positive _ (inA i hi)) (positive _ (inA j hj)) (rank.radial i (old i hi) j (old j hj) ij)
  have found := rooted_polygon_of_labelled_points (p := rank.point) (C := C) (r := (0,0))
    (by omega) rootNew inA (fun i hi j hj eq => rank.old_inj (old i hi) (old j hj) eq) gp fresh
    (ordered_quad_turns ab bc cd abc abd acd bcd) rootPairs
  rw [card] at found
  obtain ⟨P,hP,contains,subset,convex⟩ := found
  apply noFive
  refine ⟨P,hP,contains,subset.trans (Set.insert_subset_insert ?_),convex⟩
  rintro x ⟨i,hi,rfl⟩
  exact inA i hi

theorem bad_pairs_to_one_side (A : Finset Point) (q : Point)
    (positive : ∀ a ∈ A, 0 < a.1) (negative : q.1 < 0)
    (general : ES8Final.GeneralPosition (insert (0,0) (insert q A)))
    (noFive : ¬ HasRootedPolygon 5 (0,0) (↑A : Set Point)) : AllBadRight A q ∨ AllBadLeft A q := by
  obtain ⟨rank⟩ := exists_radialRanking A q positive general
  have h := all_bad_pairs_on_one_side (p := rank.point) (tip := A.card)
    (fun _ mem => positive _ (rank.old_in mem)) (by simpa only [rank.atTip] using negative)
    rank.radial (fun _ mem => rank.tip_x_distinct positive negative general mem) (rank.no_old_four positive general noFive)
  have lift {a b : Point} (ha : a ∈ A) (hb : b ∈ A) (ab : (viewProject a).1 < (viewProject b).1) :
      ∃ i ∈ Finset.range A.card, ∃ j ∈ Finset.range A.card, i < j ∧ rank.point i = a ∧ rank.point j = b := by
    obtain ⟨i,hi,eqi⟩ := rank.old_surjective ha
    obtain ⟨j,hj,eqj⟩ := rank.old_surjective hb
    refine ⟨i,hi,j,hj,?_,eqi,eqj⟩
    by_contra! le
    rcases le.eq_or_lt with rfl | ji
    · rw [← eqi, ← eqj] at ab
      exact (lt_irrefl _) ab
    have order := rank.radial j hj i hi ji
    rw [eqi,eqj] at order
    exact (lt_asymm ab) order
  rcases h with right | left
  · left
    intro a ha b hb ab above
    obtain ⟨i,hi,j,hj,ij,eqi,eqj⟩ := lift ha hb ab
    simpa only [rank.atTip,eqi] using right i hi j hj ij (by simpa only [rank.atTip,eqi,eqj] using above)
  · right
    intro a ha b hb ab above
    obtain ⟨i,hi,j,hj,ij,eqi,eqj⟩ := lift ha hb ab
    simpa only [rank.atTip,eqj] using left i hi j hj ij (by simpa only [rank.atTip,eqi,eqj] using above)

theorem normalized_two_viewpoints_right (n : ℕ) (ng : 4 ≤ n) (A : Finset Point) (q : Point)
    (size : Nat.choose (n-1) 2 + 1 ≤ A.card) (positive : ∀ a ∈ A, 0 < a.1) (negative : q.1 < 0)
    (general : ES8Final.GeneralPosition (insert (0,0) (insert q A)))
    (noFive : ¬ HasRootedPolygon 5 (0,0) (↑A : Set Point))
    (noPolygon : ¬ HasConvexPolygon n (↑(insert q A) : Set Point))
    (right : AllBadRight A q) : TriangleForBoth A (0,0) q := by
  classical
  obtain ⟨rank⟩ := exists_radialRanking A q positive general
  have qNew : q ∉ A := fun qIn => (lt_asymm negative) (positive q qIn)
  have rootNew : (0,0) ∉ A := fun h => by simpa using positive (0,0) h
  have h := two_viewpoints_chart_right n ng rank.point (Finset.range A.card) A.card (by simpa using size)
    (fun _ => Finset.mem_range.mp) (fun _ mem => positive _ (rank.old_in mem))
    (by simpa only [rank.atTip] using negative) rank.radial
    (fun _ mem => rank.tip_x_distinct positive negative general mem) (rank.labelled_general qNew general)
    (rank.labelled_inj qNew) (rank.no_old_four positive general noFive)
    (fun poly => noPolygon (by simpa only [← Finset.coe_image,rank.labelled_set] using poly))
    (fun i hi j hj ij bad => by
      rw [rank.atTip] at bad ⊢
      exact right _ (rank.old_in hi) _ (rank.old_in hj) (rank.radial i hi j hj ij) bad)
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,abc,abq,acq,bcq⟩ := h
  rw [rank.atTip] at abq acq bcq
  let C : Finset Nat := {a,b,c}
  have cCard : C.card = 3 := by simp [C,ne_of_lt ab,ne_of_lt bc,ne_of_lt (ab.trans bc)]
  have old (i : Nat) (hi : i ∈ C) : i ∈ Finset.range A.card := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have inA (i : Nat) (hi : i ∈ C) : rank.point i ∈ A := rank.old_in (old i hi)
  have inj : Set.InjOn rank.point (↑C : Set Nat) := fun i hi j hj eq => rank.old_inj (old i hi) (old j hj) eq
  let T := C.image rank.point
  have tCard : T.card = 3 := (Finset.card_image_of_injOn inj).trans cCard
  have chain (i : Nat) (hi : i ∈ C) (j : Nat) (hj : j ∈ C) (k : Nat) (hk : k ∈ C) (ij : i < j) (jk : j < k) :
      0 < orient (rank.point i) (rank.point j) (rank.point k) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hi hj hk
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl <;>
      first | exact abc | omega
  have rootPairs (i : Nat) (hi : i ∈ C) (j : Nat) (hj : j ∈ C) (ij : i < j) :
      0 < orient (rank.point i) (rank.point j) (0,0) :=
    root_turn_of_radial_order (positive _ (inA i hi)) (positive _ (inA j hj)) (rank.radial i (old i hi) j (old j hj) ij)
  have qPairs (i : Nat) (hi : i ∈ C) (j : Nat) (hj : j ∈ C) (ij : i < j) :
      0 < orient (rank.point i) (rank.point j) q := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | assumption | omega
  have fresh : A.card ∉ C := fun yes => (lt_irrefl _) (Finset.mem_range.mp (old _ yes))
  have gpRoot : ES8Final.GeneralPosition (insert (0,0) A) := by
    intro x hx y hy z hz xy yz xz
    have incl : insert (0,0) A ⊆ insert (0,0) (insert q A) := Finset.insert_subset_insert _ (Finset.subset_insert _ _)
    exact general x (incl hx) y (incl hy) z (incl hz) xy yz xz
  have gpQ : ES8Final.GeneralPosition (insert q A) := by
    intro x hx y hy z hz xy yz xz
    exact general x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) xy yz xz
  have withRoot := rooted_polygon_of_labelled_points (by omega : 3 ≤ C.card) rootNew inA inj gpRoot fresh chain rootPairs
  have withQ := rooted_polygon_of_labelled_points (by omega : 3 ≤ C.card) qNew inA inj gpQ fresh chain qPairs
  rw [← Finset.coe_image,cCard] at withRoot withQ
  refine ⟨T,?_,tCard,convex_of_full_rooted (by simpa only [tCard] using withRoot),
    convex_of_full_rooted (by simpa only [tCard] using withQ),?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact inA i hi
  · intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rcases lt_or_gt_of_ne (fun eq => ne (congrArg rank.point eq) : i ≠ j) with ij | ji
    · exact mul_pos (rootPairs i hi j hj ij) (qPairs i hi j hj ij)
    rw [orient_swap_first (rank.point j),orient_swap_first (rank.point j)]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (rootPairs j hj i hi ji)) (neg_lt_zero.mpr (qPairs j hj i hi ji))

end ES79.Viewpoints
