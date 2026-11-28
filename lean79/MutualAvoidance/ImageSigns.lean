import MutualAvoidance.SideTransitions

/-! Affine transports of the two secant-side conditions. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES8Projective ES8CoordinateMaps ES79.Balanced ES79.Viewpoints

theorem secant_sides_image {A B : Finset Point} (f : Point → Point) {det : ℝ} (ne : det ≠ 0)
    (orientMap : ∀ a b c, orient (f a) (f b) (f c) = det * orient a b c) (sides : SameSecantSide A B) :
    SameSecantSide (A.image f) (B.image f) := by
  classical
  intro x hx y hy xy v hv w hw
  obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨v',hv',rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨w',hw',rfl⟩ := Finset.mem_image.mp hw
  have pos := sides x' hx' y' hy' (fun eq => xy (congrArg f eq)) v' hv' w' hw'
  rw [orientMap,orientMap]
  have eq : (det * orient x' y' v')*(det * orient x' y' w') = det^2*(orient x' y' v'*orient x' y' w') := by ring
  rw [eq]
  exact mul_pos (sq_pos_of_ne_zero ne) pos

theorem opposite_to_image_iff {A : Finset Point} {a b p : Point} (f : Point → Point) {det : ℝ} (ne : det ≠ 0)
    (orientMap : ∀ a b c, orient (f a) (f b) (f c) = det * orient a b c) :
    OppositeTo (A.image f) (f a) (f b) (f p) ↔ OppositeTo A a b p := by
  classical
  have scaled (z : Point) : orient (f a) (f b) (f z) * orient (f a) (f b) (f p) =
      det^2*(orient a b z*orient a b p) := by rw [orientMap,orientMap]; ring
  constructor
  · intro h z hz
    have neg := h (f z) (Finset.mem_image_of_mem _ hz)
    rw [scaled] at neg
    exact neg_of_mul_neg_right neg (sq_nonneg _)
  · intro h x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [scaled]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ne) (h z hz)

theorem old_point_not_in_image {S : Finset Point} {p : Point} (f : Point → Point) (inj : Function.Injective f)
    (new : p ∉ S) : f p ∉ S.image f := by
  classical
  intro h
  obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
  exact new (inj eq ▸ hx)

theorem heptagon_avoidance_image {S : Finset Point} (f : Point → Point) (inj : Function.Injective f)
    (maps : MapsHull f Set.univ) (avoid : ¬ ES7Geometry.HasConvexHeptagon (↑S : Set Point)) :
    ¬ ES7Geometry.HasConvexHeptagon (↑(S.image f) : Set Point) := fun found =>
  avoid (polygon_image_pullback f S 7 inj maps found)

theorem neg_mapsHull : MapsHull (Neg.neg : Point → Point) Set.univ := by
  apply affine_mapsHull
  intro a b r s _
  simp [smul_neg,add_comm]

structure InsertionHypotheses (A B : Finset Point) (p : Point) : Prop where
  sizeA : A.card = 16
  sizeB : B.card = 16
  ab : SameSecantSide A B
  ba : SameSecantSide B A
  general : ES8Final.GeneralPosition (insert p (A ∪ B))
  fresh : p ∉ A ∪ B
  avoid : ¬ ES7Geometry.HasConvexHeptagon (↑(insert p (A ∪ B)) : Set Point)

theorem InsertionHypotheses.swap {A B : Finset Point} {p : Point} (cfg : InsertionHypotheses A B p) :
    InsertionHypotheses B A p :=
  ⟨cfg.sizeB,cfg.sizeA,cfg.ba,cfg.ab,by simpa only [Finset.union_comm B A] using cfg.general,
    by simpa only [Finset.union_comm B A] using cfg.fresh,by simpa only [Finset.union_comm B A] using cfg.avoid⟩

theorem InsertionHypotheses.image {A B : Finset Point} {p : Point} (cfg : InsertionHypotheses A B p)
    (f : Point → Point) (inj : Function.Injective f) (maps : MapsHull f Set.univ)
    {det : ℝ} (ne : det ≠ 0) (orientMap : ∀ a b c, orient (f a) (f b) (f c) = det*orient a b c) :
    InsertionHypotheses (A.image f) (B.image f) (f p) := by
  classical
  exact ⟨(Finset.card_image_of_injective _ inj).trans cfg.sizeA,
    (Finset.card_image_of_injective _ inj).trans cfg.sizeB,
    secant_sides_image f ne orientMap cfg.ab,secant_sides_image f ne orientMap cfg.ba,
    by simpa only [Finset.image_insert,Finset.image_union] using general_image f _ cfg.general ne orientMap,
    by simpa only [Finset.image_union] using old_point_not_in_image f inj cfg.fresh,
    by simpa only [Finset.image_insert,Finset.image_union] using heptagon_avoidance_image f inj maps cfg.avoid⟩

end ES79.MutualAvoidance
