import Viewpoints.AffineTransport

/-! A triangle seen from two viewpoints when a line through the first separates
the second from the point set. -/
namespace ES79.Viewpoints

open ES8Geometry ES8Projective ES8CoordinateMaps ES8BoundaryGeometry
open ES79.Balanced ES79.Alternating

private theorem reflected_hull : MapsHull reflect Set.univ := by
  apply affine_mapsHull
  intro x y a b _
  apply Prod.ext
  · simp [reflect,Prod.smul_fst,Prod.fst_add]
  · simp only [reflect,Prod.smul_snd,Prod.snd_add,smul_eq_mul]
    ring

private theorem view_reflect (p : Point) : viewProject (reflect p) = (-(viewProject p).1,(viewProject p).2) := by
  apply Prod.ext <;> simp [viewProject,reflect,neg_div]

private theorem reflected_bad_right {A : Finset Point} {q : Point} (left : AllBadLeft A q) :
    AllBadRight (A.image reflect) (reflect q) := by
  classical
  intro a ha b hb ab bad
  obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
  simp only [view_reflect,neg_lt_neg_iff] at ab ⊢
  apply left b' hb' a' ha' ab
  have flip (a b c : Point) : orient (-a.1,a.2) (-b.1,b.2) (-c.1,c.2) = orient b a c := by
    unfold orient
    dsimp
    ring
  simpa only [view_reflect,flip] using bad

theorem normalized_two_viewpoints (n : ℕ) (ng : 4 ≤ n) (A : Finset Point) (q : Point)
    (size : Nat.choose (n-1) 2 + 1 ≤ A.card) (positive : ∀ a ∈ A, 0 < a.1) (negative : q.1 < 0)
    (general : ES8Final.GeneralPosition (insert (0,0) (insert q A)))
    (noFive : ¬ HasRootedPolygon 5 (0,0) (↑A : Set Point))
    (noPolygon : ¬ HasConvexPolygon n (↑(insert q A) : Set Point)) : TriangleForBoth A (0,0) q := by
  classical
  rcases bad_pairs_to_one_side A q positive negative general noFive with right | left
  · exact normalized_two_viewpoints_right n ng A q size positive negative general noFive noPolygon right
  have inj : Function.Injective reflect := Function.LeftInverse.injective reflect_reflect
  have det (a b c : Point) : orient (reflect a) (reflect b) (reflect c) = (-1 : ℝ) * orient a b c := by simp
  have zero : reflect (0,0) = (0,0) := by simp [reflect]
  let A' := A.image reflect
  have size' : Nat.choose (n-1) 2 + 1 ≤ A'.card := by rwa [Finset.card_image_of_injective _ inj]
  have pos' (a : Point) (ha : a ∈ A') : 0 < a.1 := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact positive b hb
  have gp' : ES8Final.GeneralPosition (insert (0,0) (insert (reflect q) A')) := by
    simpa only [Finset.image_insert,zero] using
      (general_image reflect _ general (by norm_num : (-1 : ℝ) ≠ 0) det)
  have noFive' : ¬ HasRootedPolygon 5 (0,0) (↑A' : Set Point) := fun poly => noFive
    (rooted_image_pullback reflect A (0,0) 5 inj reflected_hull (by simpa only [zero] using poly))
  have avoid' : ¬ HasConvexPolygon n (↑(insert (reflect q) A') : Set Point) := fun poly => noPolygon
    (polygon_image_pullback reflect (insert q A) n inj reflected_hull (by simpa only [Finset.image_insert] using poly))
  have found := normalized_two_viewpoints_right n ng A' (reflect q) size' pos' negative gp' noFive' avoid'
    (reflected_bad_right left)
  exact triangle_image_pullback reflect A (0,0) q inj reflected_hull det (by simpa only [zero] using found)

/-- A separating line through `b` puts the old set and `q` in opposite
open half-planes. The three old vertices make a convex quadrilateral
with each viewpoint, and no one of their pair lines separates the viewpoints. -/
theorem triangle_seen_from_two_points (n : ℕ) (ng : 4 ≤ n) (A : Finset Point) (b q u : Point)
    (size : Nat.choose (n-1) 2 + 1 ≤ A.card)
    (positive : ∀ a ∈ A, 0 < projection u (a-b)) (negative : projection u (q-b) < 0)
    (general : ES8Final.GeneralPosition (insert b (insert q A)))
    (noFive : ¬ HasRootedPolygon 5 b (↑A : Set Point))
    (noPolygon : ¬ HasConvexPolygon n (↑(insert q A) : Set Point)) : TriangleForBoth A b q := by
  classical
  have detPos : 0 < u.1^2+u.2^2 := by
    by_contra! nonpositive
    have zero1 : u.1 = 0 := by nlinarith [sq_nonneg u.1,sq_nonneg u.2]
    have zero2 : u.2 = 0 := by nlinarith [sq_nonneg u.1,sq_nonneg u.2]
    simp [projection,zero1,zero2] at negative
  let f := separatingMap b u
  have inj : Function.Injective f := separatingMap_inj b u detPos
  have maps : MapsHull f Set.univ := separatingMap_hull b u
  have zero : f b = (0,0) := separatingMap_root b u
  let A' := A.image f
  have size' : Nat.choose (n-1) 2 + 1 ≤ A'.card := by rwa [Finset.card_image_of_injective _ inj]
  have pos' (a : Point) (ha : a ∈ A') : 0 < a.1 := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    exact positive z hz
  have gp' : ES8Final.GeneralPosition (insert (0,0) (insert (f q) A')) := by
    simpa only [Finset.image_insert,zero] using
      general_image f _ general (ne_of_gt detPos) (separatingMap_orient b u)
  have noFive' : ¬ HasRootedPolygon 5 (0,0) (↑A' : Set Point) := fun poly => noFive
    (rooted_image_pullback f A b 5 inj maps (by simpa only [zero] using poly))
  have avoid' : ¬ HasConvexPolygon n (↑(insert (f q) A') : Set Point) := fun poly => noPolygon
    (polygon_image_pullback f (insert q A) n inj maps (by simpa only [Finset.image_insert] using poly))
  have found := normalized_two_viewpoints n ng A' (f q) size' pos' negative gp' noFive' avoid'
  exact triangle_image_pullback f A b q inj maps (separatingMap_orient b u) (by simpa only [zero] using found)

#print axioms triangle_seen_from_two_points

end ES79.Viewpoints
