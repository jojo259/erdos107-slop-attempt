import Hexagons.Projective

/-! Coordinates in which the two neighbours of a hull corner become
the first and last rays of its projective chart. -/
namespace ES79.Hexagons

open ES8Geometry ES8Projective ES8CoordinateMaps

/-- The two indicated edges are successive counterclockwise supporting
edges, with all unmarked vertices strictly to their left. -/
structure ConsecutiveCorners (S : Set Point) (a b c : Point) : Prop where
  a_in : a ∈ S
  b_in : b ∈ S
  c_in : c ∈ S
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  left_edge : ∀ x ∈ S, x ≠ a → x ≠ b → 0 < orient a b x
  right_edge : ∀ x ∈ S, x ≠ b → x ≠ c → 0 < orient b c x

theorem ConsecutiveCorners.turn_pos {S : Set Point} {a b c : Point}
    (corners : ConsecutiveCorners S a b c) : 0 < orient a b c :=
  corners.left_edge c corners.c_in corners.ac.symm corners.bc.symm

def cornerCoordinates (a b c p : Point) : Point :=
  (orient a b p + orient b c p, orient a b p - orient b c p)

theorem corner_coordinates_origin (a b c : Point) : cornerCoordinates a b c b = (0,0) := by
  apply Prod.ext <;> simp [cornerCoordinates, orient, mul_comm]

theorem corner_coordinates_orient (a b c p q r : Point) :
    orient (cornerCoordinates a b c p) (cornerCoordinates a b c q) (cornerCoordinates a b c r) =
      (-2 * orient a b c) * orient p q r := by
  simp only [cornerCoordinates, orient]
  ring

theorem corner_coordinates_injective (a b c : Point) (noncollinear : orient a b c ≠ 0) :
    Function.Injective (cornerCoordinates a b c) := by
  intro p q equal
  have x := congrArg Prod.fst equal
  have y := congrArg Prod.snd equal
  change orient a b p + orient b c p = orient a b q + orient b c q at x
  change orient a b p - orient b c p = orient a b q - orient b c q at y
  have left : orient a b p = orient a b q := by linarith only [x,y]
  have right : orient b c p = orient b c q := by linarith only [x,y]
  have dx : orient a b c * (p.1-q.1) = 0 := by
    unfold orient at left right ⊢
    linear_combination (c.1-b.1) * left - (b.1-a.1) * right
  have dy : orient a b c * (p.2-q.2) = 0 := by
    unfold orient at left right ⊢
    linear_combination (c.2-b.2) * left - (b.2-a.2) * right
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp dx).resolve_left noncollinear))
    (sub_eq_zero.mp ((mul_eq_zero.mp dy).resolve_left noncollinear))

theorem corner_coordinates_mapsHull (a b c : Point) (S : Set Point) :
    MapsHull (cornerCoordinates a b c) S := by
  apply affine_mapsHull
  intro p q u v sum
  have edge (r s : Point) :
      orient r s (u • p + v • q) = u * orient r s p + v * orient r s q := by
    simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (-(s.1-r.1)*r.2+(s.2-r.2)*r.1) * (-sum)
  apply Prod.ext
  · simp only [cornerCoordinates, Prod.fst_add, Prod.smul_fst, smul_eq_mul, edge]
    ring
  · simp only [cornerCoordinates, Prod.snd_add, Prod.smul_snd, smul_eq_mul, edge]
    ring

theorem corner_coordinates_positive {S : Set Point} {a b c p : Point}
    (corners : ConsecutiveCorners S a b c) (hp : p ∈ S) (other : p ≠ b) :
    0 < (cornerCoordinates a b c p).1 := by
  by_cases atFirst : p = a
  · subst p
    change 0 < orient a b a + orient b c a
    rw [show orient a b a = 0 by simp [orient], zero_add, ← orient_rotate]
    exact corners.turn_pos
  by_cases atLast : p = c
  · subst p
    change 0 < orient a b c + orient b c c
    rw [show orient b c c = 0 by simp [orient, mul_comm], add_zero]
    exact corners.turn_pos
  exact add_pos (corners.left_edge p hp atFirst other) (corners.right_edge p hp other atLast)

theorem first_ray {S : Set Point} {a b c : Point} (corners : ConsecutiveCorners S a b c) :
    (project (cornerCoordinates a b c a)).1 = -1 := by
  have turn : 0 < orient b c a := by rw [← orient_rotate]; exact corners.turn_pos
  change (orient a b a - orient b c a) / (orient a b a + orient b c a) = -1
  rw [show orient a b a = 0 by simp [orient], zero_sub, zero_add, neg_div, div_self (ne_of_gt turn)]

theorem last_ray {S : Set Point} {a b c : Point} (corners : ConsecutiveCorners S a b c) :
    (project (cornerCoordinates a b c c)).1 = 1 := by
  change (orient a b c - orient b c c) / (orient a b c + orient b c c) = 1
  rw [show orient b c c = 0 by simp [orient, mul_comm], sub_zero, add_zero,
    div_self (ne_of_gt corners.turn_pos)]

theorem between_rays {S : Set Point} {a b c p : Point} (corners : ConsecutiveCorners S a b c)
    (hp : p ∈ S) (pa : p ≠ a) (pb : p ≠ b) (pc : p ≠ c) :
    -1 < (project (cornerCoordinates a b c p)).1 ∧
      (project (cornerCoordinates a b c p)).1 < 1 := by
  have L := corners.left_edge p hp pa pb
  have R := corners.right_edge p hp pb pc
  have positive := add_pos L R
  change -1 < (orient a b p-orient b c p)/(orient a b p+orient b c p) ∧
    (orient a b p-orient b c p)/(orient a b p+orient b c p) < 1
  constructor
  · apply (lt_div_iff₀ positive).mpr
    linarith only [L]
  · apply (div_lt_iff₀ positive).mpr
    linarith only [R]

end ES79.Hexagons
