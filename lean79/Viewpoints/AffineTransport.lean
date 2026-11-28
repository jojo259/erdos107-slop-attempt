import Viewpoints.Normalized
import Balanced.Cuts

/-! Affine changes of coordinates preserve the two-viewpoint statement. -/
namespace ES79.Viewpoints

open ES8Geometry ES8Projective ES8CoordinateMaps ES79.Balanced

private theorem preimage_finset {f : Point → Point} {A T : Finset Point}
    (inj : Function.Injective f) (within : T ⊆ A.image f) :
    ∃ P : Finset Point, P ⊆ A ∧ P.card = T.card ∧ P.image f = T := by
  classical
  let P := A.filter (fun a => f a ∈ T)
  have eq : P.image f = T := by
    ext t
    constructor
    · intro ht
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp ha).2
    · intro ht
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (within ht)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,ht⟩)
  exact ⟨P,Finset.filter_subset _ _,(Finset.card_image_of_injective _ inj).symm.trans (congrArg Finset.card eq),eq⟩

private theorem finset_convex_pullback (f : Point → Point) (A : Finset Point)
    (inj : Function.Injective f) (maps : MapsHull f Set.univ)
    (found : ConvexPosition (↑(A.image f) : Set Point)) : ConvexPosition (↑A : Set Point) := by
  apply convex_pullback f _ inj.injOn
  · intro S _ p _ inside
    exact maps S (Set.subset_univ _) p (Set.mem_univ _) inside
  · rwa [← Finset.coe_image]

theorem polygon_image_pullback (f : Point → Point) (A : Finset Point) (n : ℕ)
    (inj : Function.Injective f) (maps : MapsHull f Set.univ)
    (found : HasConvexPolygon n (↑(A.image f) : Set Point)) : HasConvexPolygon n (↑A : Set Point) := by
  obtain ⟨T,size,within,convex⟩ := found
  obtain ⟨P,hP,card,eq⟩ := preimage_finset inj (Finset.coe_subset.mp within)
  exact ⟨P,card.trans size,Finset.coe_subset.mpr hP,finset_convex_pullback f P inj maps (by rwa [eq])⟩

theorem rooted_image_pullback (f : Point → Point) (A : Finset Point) (b : Point) (n : ℕ)
    (inj : Function.Injective f) (maps : MapsHull f Set.univ)
    (found : HasRootedPolygon n (f b) (↑(A.image f) : Set Point)) : HasRootedPolygon n b (↑A : Set Point) := by
  classical
  obtain ⟨T,size,root,within,convex⟩ := found
  have incl : T ⊆ (insert b A).image f := by
    apply Finset.coe_subset.mp
    rwa [Finset.image_insert,Finset.coe_insert]
  obtain ⟨P,hP,card,eq⟩ := preimage_finset inj incl
  have bIn : b ∈ P := by
    obtain ⟨a,ha,equal⟩ := Finset.mem_image.mp (show f b ∈ P.image f by rwa [eq])
    exact inj equal ▸ ha
  exact ⟨P,card.trans size,bIn,by simpa only [Finset.coe_insert] using Finset.coe_subset.mpr hP,
    finset_convex_pullback f P inj maps (by rwa [eq])⟩

theorem triangle_image_pullback (f : Point → Point) (A : Finset Point) (b q : Point)
    (inj : Function.Injective f) (maps : MapsHull f Set.univ) {d : ℝ}
    (orientMap : ∀ a b c, orient (f a) (f b) (f c) = d * orient a b c)
    (found : TriangleForBoth (A.image f) (f b) (f q)) : TriangleForBoth A b q := by
  classical
  obtain ⟨T,within,size,first,second,same⟩ := found
  obtain ⟨P,sub,card,eq⟩ := preimage_finset inj within
  refine ⟨P,sub,card.trans size,finset_convex_pullback f _ inj maps (by rwa [Finset.image_insert,eq]),
    finset_convex_pullback f _ inj maps (by rwa [Finset.image_insert,eq]),?_⟩
  intro x hx y hy ne
  have xIn : f x ∈ T := eq ▸ Finset.mem_image_of_mem _ hx
  have yIn : f y ∈ T := eq ▸ Finset.mem_image_of_mem _ hy
  have signs := same (f x) xIn (f y) yIn (fun equal => ne (inj equal))
  simp only [orientMap] at signs
  have identity : (d * orient x y b) * (d * orient x y q) = d^2 * (orient x y b * orient x y q) := by ring
  rw [identity] at signs
  exact pos_of_mul_pos_right signs (sq_nonneg _)

theorem general_image (f : Point → Point) (A : Finset Point) (general : ES8Final.GeneralPosition A)
    {d : ℝ} (det : d ≠ 0) (orientMap : ∀ a b c, orient (f a) (f b) (f c) = d * orient a b c) :
    ES8Final.GeneralPosition (A.image f) := by
  classical
  intro a ha b hb c hc ab bc ac
  obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c',hc',rfl⟩ := Finset.mem_image.mp hc
  rw [orientMap]
  exact mul_ne_zero det (general _ ha' _ hb' _ hc' (fun eq => ab (congrArg f eq))
    (fun eq => bc (congrArg f eq)) (fun eq => ac (congrArg f eq)))

noncomputable def separatingMap (b u x : Point) : Point :=
  (projection u (x-b), -u.2*(x.1-b.1) + u.1*(x.2-b.2))

theorem separatingMap_root (b u : Point) : separatingMap b u b = (0,0) := by
  apply Prod.ext <;> simp [separatingMap,projection]

theorem separatingMap_orient (b u a c d : Point) :
    orient (separatingMap b u a) (separatingMap b u c) (separatingMap b u d) =
      (u.1^2+u.2^2) * orient a c d := by
  unfold separatingMap projection orient
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring

theorem separatingMap_inj (b u : Point) (positive : 0 < u.1^2+u.2^2) :
    Function.Injective (separatingMap b u) := by
  intro x y eq
  have first := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  simp only [separatingMap,projection,Prod.fst_sub,Prod.snd_sub] at first second
  apply Prod.ext
  · apply mul_left_cancel₀ (ne_of_gt positive)
    linear_combination u.1 * first - u.2 * second
  · apply mul_left_cancel₀ (ne_of_gt positive)
    linear_combination u.2 * first + u.1 * second

theorem separatingMap_hull (b u : Point) : MapsHull (separatingMap b u) Set.univ := by
  apply affine_mapsHull
  intro a c s t mix
  apply Prod.ext
  · simp only [separatingMap,projection,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add,smul_eq_mul]
    linear_combination (u.1*b.1 + u.2*b.2) * mix
  · simp only [separatingMap,Prod.smul_snd,Prod.smul_fst,Prod.fst_add,Prod.snd_add,smul_eq_mul]
    linear_combination (-u.2*b.1 + u.1*b.2) * mix

end ES79.Viewpoints
