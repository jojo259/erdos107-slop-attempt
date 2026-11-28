import Alternating.EvenSeven
import Alternating.Signs

/-! Geometric clauses that hold in every realization of the old order type. -/
namespace ES79.MovingCore

open ES8Geometry ES79.Alternating

abbrev LabelTurn (p : Nat → Point) (a b c : Nat) : ℝ := orient (p a) (p b) (p c)

def LabelGeneral (n : Nat) (p : Nat → Point) : Prop :=
  ∀ a b c : Nat, a < n → b < n → c < n → a ≠ b → a ≠ c → b ≠ c →
    LabelTurn p a b c ≠ 0

def integerPoint (coordinates : Array (ℤ × ℤ)) (i : Nat) : ℤ × ℤ :=
  coordinates[i]?.getD (0,0)

def realPoint (coordinates : Array (ℤ × ℤ)) (i : Nat) : Point :=
  ((integerPoint coordinates i).1, (integerPoint coordinates i).2)

def intTurn (coordinates : Array (ℤ × ℤ)) (i j k : Nat) : ℤ :=
  let a := integerPoint coordinates i
  let b := integerPoint coordinates j
  let c := integerPoint coordinates k
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

theorem real_turn (coordinates : Array (ℤ × ℤ)) (i j k : Nat) :
    LabelTurn (realPoint coordinates) i j k = (intTurn coordinates i j k : ℝ) := by
  simp [realPoint, orient, intTurn]

def SameOldSigns (n : Nat) (coordinates : Array (ℤ × ℤ)) (p : Nat → Point) : Prop :=
  ∀ a b c, a < b → b < c → c < n →
    (LabelTurn p a b c < 0 ↔ intTurn coordinates a b c < 0)

theorem circuit_signs (a b c d : Point) (abc : orient a b c ≠ 0) :
    (0 < orient a b c ∨ orient a b d < 0 ∨ 0 < orient a c d ∨ orient b c d < 0) ∧
    (orient a b c < 0 ∨ 0 < orient a b d ∨ orient a c d < 0 ∨ 0 < orient b c d) := by
  have sum := affine_sum a b c d
  constructor <;> by_contra! no
  · have h : orient a b c < 0 := lt_of_le_of_ne no.1 abc
    linarith only [sum,h,no.2.1,no.2.2.1,no.2.2.2]
  · have h : 0 < orient a b c := lt_of_le_of_ne no.1 (Ne.symm abc)
    linarith only [sum,h,no.2.1,no.2.2.1,no.2.2.2]

private noncomputable def foldedScore (p r a b : Point) : ℝ :=
  orient p a b / (orient p r a * orient p r b)

private theorem folded_score_add (p r a b c : Point)
    (ra : orient p r a ≠ 0) (rb : orient p r b ≠ 0) (rc : orient p r c ≠ 0) :
    foldedScore p r a b + foldedScore p r b c = foldedScore p r a c := by
  have det := grassmann_plucker p r a b c
  unfold foldedScore
  field_simp
  linear_combination det

private theorem folded_score_product (p r a b : Point)
    (ra : orient p r a ≠ 0) (rb : orient p r b ≠ 0) :
    foldedScore p r a b * (orient p r a * orient p r b)^2 =
      orient p r a * orient p r b * orient p a b := by
  unfold foldedScore
  field_simp

theorem folded_transitivity (p r a b c : Point)
    (ra : orient p r a ≠ 0) (rb : orient p r b ≠ 0) (rc : orient p r c ≠ 0) :
    let x := orient p r a * orient p r b * orient p a b
    let y := orient p r b * orient p r c * orient p b c
    let z := orient p r a * orient p r c * orient p a c
    (0 < x → 0 < y → 0 < z) ∧ (x < 0 → y < 0 → z < 0) := by
  have ab := folded_score_product p r a b ra rb
  have bc := folded_score_product p r b c rb rc
  have ac := folded_score_product p r a c ra rc
  have zab := sq_pos_of_ne_zero (mul_ne_zero ra rb)
  have zbc := sq_pos_of_ne_zero (mul_ne_zero rb rc)
  have zac := sq_pos_of_ne_zero (mul_ne_zero ra rc)
  have sum := folded_score_add p r a b c ra rb rc
  constructor
  · intro x y
    rw [← ab] at x
    rw [← bc] at y
    rw [← ac]
    apply mul_pos _ zac
    rw [← sum]
    exact add_pos (pos_of_mul_pos_left x zab.le) (pos_of_mul_pos_left y zbc.le)
  · intro x y
    rw [← ab] at x
    rw [← bc] at y
    rw [← ac]
    apply mul_neg_of_neg_of_pos _ zac
    rw [← sum]
    exact add_neg (neg_of_mul_neg_left x zab.le) (neg_of_mul_neg_left y zbc.le)

end ES79.MovingCore
