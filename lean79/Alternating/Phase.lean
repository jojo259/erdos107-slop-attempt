import Alternating.Determinants

/-! The phase and transitivity identities for synchronizing alternating pairs. -/
namespace ES79.Alternating

open ES8Geometry

/-- Once the two pairs with the reference triangle are aligned, the remaining
pair cannot have the third cyclic offset. -/
theorem impossible_third_phase (p : Nat → Point)
    (ab : CyclicOn p [0,1,3,4,6,7]) (ac : CyclicOn p [0,2,3,5,6,8])
    (bc : CyclicOn p [1,8,4,2,7,5]) : False := by
  let D (a b c : Nat) := orient (p a) (p b) (p c)
  have d013 : 0 < D 0 1 3 := positive_of_positions (i := 0) (j := 1) (k := 2) ab
    (by decide) (by decide) (by decide)
  have d014 : 0 < D 0 1 4 := positive_of_positions (i := 0) (j := 1) (k := 3) ab
    (by decide) (by decide) (by decide)
  have d023 : 0 < D 0 2 3 := positive_of_positions (i := 0) (j := 1) (k := 2) ac
    (by decide) (by decide) (by decide)
  have d025 : 0 < D 0 2 5 := positive_of_positions (i := 0) (j := 1) (k := 3) ac
    (by decide) (by decide) (by decide)
  have d034 : 0 < D 0 3 4 := positive_of_positions (i := 0) (j := 2) (k := 3) ab
    (by decide) (by decide) (by decide)
  have d035 : 0 < D 0 3 5 := positive_of_positions (i := 0) (j := 2) (k := 3) ac
    (by decide) (by decide) (by decide)
  have raw142 : 0 < D 1 4 2 := positive_of_positions (i := 0) (j := 2) (k := 3) bc
    (by decide) (by decide) (by decide)
  have d124 : D 1 2 4 < 0 := by
    dsimp [D] at raw142 ⊢
    rwa [orient_swap_last, Left.neg_pos_iff] at raw142
  have d125 : 0 < D 1 2 5 := positive_of_positions (i := 0) (j := 3) (k := 5) bc
    (by decide) (by decide) (by decide)
  have d145 : 0 < D 1 4 5 := positive_of_positions (i := 0) (j := 2) (k := 5) bc
    (by decide) (by decide) (by decide)
  have raw425 : 0 < D 4 2 5 := positive_of_positions (i := 2) (j := 3) (k := 5) bc
    (by decide) (by decide) (by decide)
  have d245 : D 2 4 5 < 0 := by
    dsimp [D] at raw425 ⊢
    rwa [orient_swap_first, Left.neg_pos_iff] at raw425
  have g₀ : D 0 1 2 * D 0 3 4 - D 0 1 3 * D 0 2 4 + D 0 1 4 * D 0 2 3 = 0 := by
    unfold D orient
    ring
  have g₁ : D 0 1 2 * D 0 3 5 - D 0 1 3 * D 0 2 5 + D 0 1 5 * D 0 2 3 = 0 := by
    unfold D orient
    ring
  have g₂ : -(D 0 1 2) * D 1 4 5 + D 0 1 4 * D 1 2 5 - D 0 1 5 * D 1 2 4 = 0 := by
    unfold D orient
    ring
  have g₃ : D 0 1 2 * D 2 4 5 - D 0 2 4 * D 1 2 5 + D 0 2 5 * D 1 2 4 = 0 := by
    unfold D orient
    ring
  have negative : D 0 1 2 < 0 := by
    by_contra! nonnegative
    have y : 0 < D 0 2 4 := by
      by_contra! hy
      linarith only [g₀, mul_nonneg nonnegative d034.le,
        mul_nonpos_of_nonneg_of_nonpos d013.le hy, mul_pos d014 d023]
    linarith only [g₃, mul_nonpos_of_nonneg_of_nonpos nonnegative d245.le,
      mul_pos y d125, mul_neg_of_pos_of_neg d025 d124]
  have z : 0 < D 0 1 5 := by
    by_contra! hz
    linarith only [g₁, mul_neg_of_neg_of_pos negative d035, mul_pos d013 d025,
      mul_nonpos_of_nonpos_of_nonneg hz d023.le]
  linarith only [g₂, mul_pos (neg_pos.mpr negative) d145, mul_pos d014 d125,
    mul_neg_of_pos_of_neg z d124]

/-- The three available pair precedences cannot form a directed cycle. -/
theorem impossible_precedence_cycle (p : Nat → Point)
    (ab : CyclicOn p [0,1,3,4,6,7]) (bc : CyclicOn p [1,2,4,5,7,8])
    (ca : CyclicOn p [2,0,5,3,8,6]) : False := by
  let D (a b c : Nat) := orient (p a) (p b) (p c)
  have d014 : 0 < D 0 1 4 := positive_of_positions (i := 0) (j := 1) (k := 3) ab
    (by decide) (by decide) (by decide)
  have d016 : 0 < D 0 1 6 := positive_of_positions (i := 0) (j := 1) (k := 4) ab
    (by decide) (by decide) (by decide)
  have d034 : 0 < D 0 3 4 := positive_of_positions (i := 0) (j := 2) (k := 3) ab
    (by decide) (by decide) (by decide)
  have d036 : 0 < D 0 3 6 := positive_of_positions (i := 1) (j := 3) (k := 5) ca
    (by decide) (by decide) (by decide)
  have d046 : 0 < D 0 4 6 := positive_of_positions (i := 0) (j := 3) (k := 4) ab
    (by decide) (by decide) (by decide)
  have d124 : 0 < D 1 2 4 := positive_of_positions (i := 0) (j := 1) (k := 2) bc
    (by decide) (by decide) (by decide)
  have d136 : 0 < D 1 3 6 := positive_of_positions (i := 1) (j := 2) (k := 4) ab
    (by decide) (by decide) (by decide)
  have d146 : 0 < D 1 4 6 := positive_of_positions (i := 1) (j := 3) (k := 4) ab
    (by decide) (by decide) (by decide)
  have d236 : 0 < D 2 3 6 := positive_of_positions (i := 0) (j := 3) (k := 5) ca
    (by decide) (by decide) (by decide)
  have raw203 : 0 < D 2 0 3 := positive_of_positions (i := 0) (j := 1) (k := 3) ca
    (by decide) (by decide) (by decide)
  have d023 : D 0 2 3 < 0 := by
    dsimp [D] at raw203 ⊢
    rwa [orient_swap_first, Left.neg_pos_iff] at raw203
  have raw206 : 0 < D 2 0 6 := positive_of_positions (i := 0) (j := 1) (k := 5) ca
    (by decide) (by decide) (by decide)
  have d026 : D 0 2 6 < 0 := by
    dsimp [D] at raw206 ⊢
    rwa [orient_swap_first, Left.neg_pos_iff] at raw206
  have g₀ : D 0 2 3 * D 0 4 6 - D 0 2 4 * D 0 3 6 + D 0 2 6 * D 0 3 4 = 0 := by
    unfold D orient
    ring
  have g₁ : -(D 0 1 2) * D 1 4 6 + D 0 1 4 * D 1 2 6 - D 0 1 6 * D 1 2 4 = 0 := by
    unfold D orient
    ring
  have g₂ : D 0 1 6 * D 2 3 6 - D 0 2 6 * D 1 3 6 + D 0 3 6 * D 1 2 6 = 0 := by
    unfold D orient
    ring
  have y : D 0 2 4 < 0 := by
    by_contra! hy
    linarith only [g₀, mul_neg_of_neg_of_pos d023 d046, mul_nonneg hy d036.le,
      mul_neg_of_neg_of_pos d026 d034]
  have z : D 1 2 6 < 0 := by
    by_contra! hz
    linarith only [g₂, mul_pos d016 d236, mul_neg_of_neg_of_pos d026 d136,
      mul_nonneg d036.le hz]
  have x : D 0 1 2 < 0 := by
    by_contra! hx
    linarith only [g₁, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) d146.le,
      mul_neg_of_pos_of_neg d014 z, mul_pos d016 d124]
  linarith only [affine_sum (p 0) (p 1) (p 2) (p 4), x, y, d014, d124]

end ES79.Alternating
