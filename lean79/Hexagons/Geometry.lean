import Alternating.EvenSeven
import Alternating.Signs
import Hexagons.OrderedSigns
import ES8ProjectiveTransfer

/-! Six points in convex position and their determinant characterizations. -/
namespace ES79.Hexagons

open ES8Geometry ES8BalancedGeometry ES79.Alternating

def HasConvexHexagon (S : Set Point) : Prop :=
  ∃ T : Finset Point, T.card = 6 ∧ (↑T : Set Point) ⊆ S ∧ ConvexPosition (↑T : Set Point)

theorem hasHexagon_mono {S T : Set Point} (subset : S ⊆ T)
    (found : HasConvexHexagon S) : HasConvexHexagon T := by
  obtain ⟨poly, size, within, convex⟩ := found
  exact ⟨poly, size, within.trans subset, convex⟩

theorem hexagon_of_positive_increasing_quads (p : Nat → Point) (word : List Nat)
    (sorted : word.SortedLT) (six : word.length = 6)
    (distinct : ∀ i ∈ word, ∀ j ∈ word, p i = p j → i = j)
    (general : ∀ i ∈ word, ∀ j ∈ word, ∀ k ∈ word,
      i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0)
    (even : ∀ a ∈ word, ∀ b ∈ word, ∀ c ∈ word, ∀ d ∈ word,
      a < b → b < c → c < d → 0 < quadProduct (p a) (p b) (p c) (p d)) :
    HasConvexHexagon (p '' {i | i ∈ word}) := by
  obtain ⟨S, size, within, convex⟩ :=
    convex_image_of_positive_increasing_quads p word sorted (by omega) distinct general even
  exact ⟨S, size.trans six, within, convex⟩

theorem hexagon_of_cyclic (p : Nat → Point) (positive : CyclicPositive 6 p)
    (S : Set Point) (inside : ∀ i, i < 6 → p i ∈ S) : HasConvexHexagon S := by
  classical
  let T := (Finset.range 6).image p
  have inj : Set.InjOn p (↑(Finset.range 6) : Set Nat) := by
    intro i hi j hj equal
    have hi' : i < 6 := by simpa using hi
    have hj' : j < 6 := by simpa using hj
    rcases lt_trichotomy i j with lt | same | gt
    · exact False.elim (cyclic_points_distinct 6 (by decide) p positive i j hi' hj' lt equal)
    · exact same
    · exact False.elim (cyclic_points_distinct 6 (by decide) p positive j i hj' hi' gt equal.symm)
  have size : T.card = 6 := by simp [T, Finset.card_image_of_injOn inj]
  have points : (↑T : Set Point) = {v | ∃ i, i < 6 ∧ p i = v} := by
    ext v
    simp [T]
  refine ⟨T,size,?_,?_⟩
  · rw [points]
    rintro _ ⟨i, hi, rfl⟩
    exact inside i hi
  · rw [points]
    exact cyclic_positive_convex_position 6 (by decide) p positive

private theorem sign_of_cup {n : Nat} (c : Configuration n) {a b k : Fin n}
    (ab : a < b) (bk : b < k) :
    HasSign (!c.cup a.val b.val k.val) (orient (c.point a) (c.point b) (c.point k)) := by
  cases value : c.cup a.val b.val k.val with
  | true => exact (c.cup_sign a b k).mp value
  | false =>
    have nonpos : orient (c.point a) (c.point b) (c.point k) ≤ 0 := by
      apply le_of_not_gt
      intro positive
      have impossible := (c.cup_sign a b k).mpr positive
      simp [value] at impossible
    have strict := nonpos.lt_of_ne (c.generalPosition a b k ab bk)
    exact strict

private theorem same_sign_product {x y : ℝ} {b : Bool}
    (hx : HasSign b x) (hy : HasSign b y) : 0 < x*y := by
  cases b
  · exact mul_pos hx hy
  · exact mul_pos_of_neg_of_neg hx hy

theorem positive_product_of_convex_quad {n : Nat} (c : Configuration n) {a b d e : Fin n}
    (ab : a < b) (bd : b < d) (de : d < e)
    (hex : convexQuad (c.cup a.val b.val d.val) (c.cup a.val b.val e.val)
      (c.cup a.val d.val e.val) (c.cup b.val d.val e.val) = true) :
    0 < quadProduct (c.point a) (c.point b) (c.point d) (c.point e) := by
  have equal : c.cup a.val b.val d.val = c.cup a.val b.val e.val ∧
      c.cup a.val d.val e.val = c.cup b.val d.val e.val := by
    simpa [convexQuad, Bool.and_eq_true] using hex
  have abc := sign_of_cup c ab bd
  have abd := sign_of_cup c ab (lt_trans bd de)
  have acd := sign_of_cup c (lt_trans ab bd) de
  have bcd := sign_of_cup c bd de
  rw [equal.1] at abc
  rw [equal.2] at acd
  have left := same_sign_product abc abd
  have right := same_sign_product acd bcd
  unfold quadProduct
  rw [mul_assoc (orient (c.point a) (c.point b) (c.point d) *
    orient (c.point a) (c.point b) (c.point e))]
  exact mul_pos left right

end ES79.Hexagons
