import MutualAvoidance.Separators

/-! The two augmented cuts and the separating line through the insertion. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating ES79.Balanced

theorem thresholds_of_separation {A B : Finset Point} (sep : StrictlySeparated A B) :
    ∃ u : Point, ∃ t : ℝ, (∀ a ∈ A, projection u a < t) ∧ (∀ b ∈ B, t < projection u b) := by
  classical
  obtain ⟨u,ordered⟩ := sep
  have apart : ∀ a ∈ A.image (projection u), ∀ b ∈ B.image (projection u), a < b := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact ordered a ha b hb
  obtain ⟨t,low,high⟩ := exists_strict_threshold _ _ apart
  exact ⟨u,t,fun a ha => low _ (Finset.mem_image_of_mem _ ha),fun b hb => high _ (Finset.mem_image_of_mem _ hb)⟩

theorem separator_through_insertion {A B : Finset Point} {p : Point}
    (small : StrictlySeparated A (insert p B)) (large : StrictlySeparated (insert p A) B) :
    ∃ u : Point, (∀ a ∈ A, projection u a < projection u p) ∧ (∀ b ∈ B, projection u p < projection u b) := by
  obtain ⟨u,l,insideU,outsideU⟩ := thresholds_of_separation small
  obtain ⟨v,r,insideV,outsideV⟩ := thresholds_of_separation large
  let f (x : Point) := projection u x - l
  let g (x : Point) := projection v x - r
  let a := -g p
  let b := f p
  have apos : 0 < a := neg_pos.mpr (sub_neg.mpr (insideV p (Finset.mem_insert_self _ _)))
  have bpos : 0 < b := sub_pos.mpr (outsideU p (Finset.mem_insert_self _ _))
  let w := a • u + b • v
  let h (x : Point) := a * f x + b * g x
  have vanish : h p = 0 := by dsimp [h,a,b]; ring
  have affine (x : Point) : projection w x = h x + a*l + b*r := by
    simp only [w,projection,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,h,f,g]
    ring
  refine ⟨w,?_,?_⟩
  · intro x hx
    have both : h x < 0 := add_neg (mul_neg_of_pos_of_neg apos (sub_neg.mpr (insideU x hx)))
      (mul_neg_of_pos_of_neg bpos (sub_neg.mpr (insideV x (Finset.mem_insert_of_mem hx))))
    rw [affine,affine,vanish]
    linarith only [both]
  · intro x hx
    have both : 0 < h x := add_pos (mul_pos apos (sub_pos.mpr (outsideU x (Finset.mem_insert_of_mem hx))))
      (mul_pos bpos (sub_pos.mpr (outsideV x hx)))
    rw [affine,affine,vanish]
    linarith only [both]

def OppositeTo (A : Finset Point) (a b p : Point) : Prop :=
  ∀ x ∈ A, orient a b x * orient a b p < 0

theorem side_of_nonseparating_secant {A B : Finset Point} {a b p x : Point}
    (same : SameSecantSide B A) (ha : a ∈ B) (hb : b ∈ B) (ab : a ≠ b)
    (xIn : x ∈ A) (pz : orient a b p ≠ 0) (notSeparating : ¬ OppositeTo A a b p) :
    0 < orient a b x * orient a b p := by
  have xz : orient a b x ≠ 0 := fun zero => by
    have pos := same a ha b hb ab x xIn x xIn
    simp [zero] at pos
  rcases lt_or_gt_of_ne (mul_ne_zero xz pz) with neg | pos
  · exfalso
    apply notSeparating
    intro z hz
    rcases mul_neg_iff.mp neg with ⟨xPos,pNeg⟩ | ⟨xNeg,pPos⟩
    · have zPos := pos_of_mul_pos_left (same a ha b hb ab z hz x xIn) xPos.le
      exact mul_neg_of_pos_of_neg zPos pNeg
    · have zNeg := neg_of_mul_pos_left (same a ha b hb ab z hz x xIn) xNeg.le
      exact mul_neg_of_neg_of_pos zNeg pPos
  · exact pos

theorem outside_hull_of_separating_secant {A : Finset Point} {a b p : Point}
    (nonempty : A.Nonempty) (sep : OppositeTo A a b p) : p ∉ convexHull ℝ (↑A : Set Point) := by
  obtain ⟨x,hx⟩ := nonempty
  intro inHull
  rcases mul_neg_iff.mp (sep x hx) with ⟨_,pNeg⟩ | ⟨_,pPos⟩
  · have other (z : Point) (hz : z ∈ A) : orient b a z ≤ 0 := by
      rw [orient_swap_first]
      exact neg_nonpos.mpr (pos_of_mul_neg_left (sep z hz) pNeg.le).le
    have hull := convexHull_subset_of_nonpositive other inHull
    rw [orient_swap_first] at hull
    exact (not_lt_of_ge hull) (neg_pos.mpr pNeg)
  · have other (z : Point) (hz : z ∈ A) : orient a b z ≤ 0 :=
      (neg_of_mul_neg_left (sep z hz) pPos.le).le
    exact (not_lt_of_ge (convexHull_subset_of_nonpositive other inHull)) pPos

theorem augmented_separation_inside_old_hull {A B : Finset Point} {p : Point}
    (nonempty : A.Nonempty) (size : 2 ≤ B.card) (same : SameSecantSide B A)
    (general : ES8Final.GeneralPosition (insert p B)) (outsideB : p ∉ convexHull ℝ (↑B : Set Point))
    (insideOld : p ∈ convexHull ℝ (↑(A ∪ B) : Set Point)) : StrictlySeparated B (insert p A) := by
  classical
  obtain ⟨a,ha,b,hb,ab,pPos,bLower⟩ := visible_support_pair B p size general outsideB
  obtain ⟨x,hx⟩ := nonempty
  have nz : orient a b x ≠ 0 := fun zero => by
    have c := same a ha b hb ab x hx x hx
    simp [zero] at c
  rcases lt_or_gt_of_ne nz with neg | pos
  · exfalso
    have all (z : Point) (hz : z ∈ A ∪ B) : orient a b z ≤ 0 := by
      rcases Finset.mem_union.mp hz with inA | inB
      · exact (neg_of_mul_pos_left (same a ha b hb ab z inA x hx) neg.le).le
      · exact bLower z inB
    exact (not_lt_of_ge (convexHull_subset_of_nonpositive all insideOld)) pPos
  · exact strict_augmented_of_visible_pair bLower
      (fun z hz => pos_of_mul_pos_left (same a ha b hb ab z hz x hx) pos.le) pPos

theorem augmented_separation_if_no_separating_pair {A B : Finset Point} {p : Point}
    (nonempty : A.Nonempty) (size : 2 ≤ B.card) (separated : StrictlySeparated A B)
    (same : SameSecantSide B A) (general : ES8Final.GeneralPosition (insert p (A ∪ B)))
    (pNew : p ∉ B) (none : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ OppositeTo A a b p) :
    StrictlySeparated B (insert p A) := by
  classical
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨u,ordered⟩ := separated
  have outside : x ∉ convexHull ℝ (↑B : Set Point) := exterior_of_strict_projection u (ordered x hx)
  have genX : ES8Final.GeneralPosition (insert x B) := general_mono general (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | inB
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ inB))
  obtain ⟨a,ha,b,hb,ab,xPos,bLower⟩ := visible_support_pair B x size genX outside
  have aPos (z : Point) (hz : z ∈ A) : 0 < orient a b z :=
    pos_of_mul_pos_left (same a ha b hb ab z hz x hx) xPos.le
  have pz := general a (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))
    b (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb)) p (Finset.mem_insert_self _ _) ab
    (fun eq => pNew (eq ▸ hb)) (fun eq => pNew (eq ▸ ha))
  exact strict_augmented_of_visible_pair bLower aPos
    (pos_of_mul_pos_right (side_of_nonseparating_secant same ha hb ab hx pz (none a ha b hb ab)) xPos.le)

end ES79.MutualAvoidance
