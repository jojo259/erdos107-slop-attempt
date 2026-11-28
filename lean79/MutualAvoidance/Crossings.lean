import MutualAvoidance.Separators

/-! Two secant crossings on opposite rays contradict a rooted four-chain. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating

noncomputable def raySlope (x : Point) : ℝ := x.2 / x.1

theorem ray_orient {a b : Point} (an : a.1 ≠ 0) (bn : b.1 ≠ 0) :
    orient (0,0) a b = a.1*b.1*(raySlope b-raySlope a) := by
  unfold orient raySlope
  dsimp
  field_simp
  ring

theorem same_ray_slope {a b : Point} (an : a.1 ≠ 0) (bn : b.1 ≠ 0) (col : orient (0,0) a b = 0) :
    raySlope a = raySlope b := by
  rw [ray_orient an bn] at col
  exact (sub_eq_zero.mp ((mul_eq_zero.mp col).resolve_left (mul_ne_zero an bn))).symm

theorem x_nonzero_of_same_ray {a z : Point} (aNew : a ≠ (0,0)) (zPos : 0 < z.1)
    (col : orient (0,0) a z = 0) : a.1 ≠ 0 := by
  intro aZero
  have eq : a.2*z.1 = 0 := by
    unfold orient at col
    dsimp at col
    rw [aZero] at col
    linarith
  apply aNew
  exact Prod.ext aZero ((mul_eq_zero.mp eq).resolve_right (ne_of_gt zPos))

theorem crossing_ratio {a b w z : Point} (larger : a.1 < w.1)
    (through : orient (0,0) a w = 0) (side : 0 < orient a b w * orient a b z) :
    0 < a.1 ↔ orient a b (0,0) * orient a b z < 0 := by
  have identity : (w.1-a.1)*orient a b (0,0) + a.1*orient a b w =
      (b.1-a.1)*orient (0,0) a w := by unfold orient; dsimp; ring
  rw [through,mul_zero] at identity
  have scaled : (w.1-a.1)*(orient a b (0,0)*orient a b z) = -a.1*(orient a b w*orient a b z) := by
    linear_combination orient a b z * identity
  have wx := sub_pos.mpr larger
  constructor
  · intro positive
    have negative := mul_neg_of_neg_of_pos (neg_lt_zero.mpr positive) side
    rw [← scaled] at negative
    exact neg_of_mul_neg_right negative wx.le
  · intro negative
    have scaled_negative := mul_neg_of_pos_of_neg wx negative
    rw [scaled] at scaled_negative
    exact neg_lt_zero.mp (neg_of_mul_neg_left scaled_negative side.le)

theorem ordered_pair_relative_to_root {f : Nat → Point} (chain : CyclicPositive 4 f)
    {i j p : Nat} (ij : i < j) (j4 : j < 4) (p4 : p < 4) :
    (i < p ∧ p < j → orient (f i) (f j) (f p) < 0) ∧
    ((p < i ∨ j < p) → 0 < orient (f i) (f j) (f p)) := by
  constructor
  · rintro ⟨ip,pj'⟩
    rw [orient_swap_last]
    exact neg_lt_zero.mpr (chain i p j ip pj' j4)
  · rintro (pi' | jp)
    · rw [← orient_rotate (f p) (f i) (f j)]
      exact chain p i j pi' ij j4
    · exact chain i j p ij jp p4

theorem ordering_at_positive_root {f : Nat → Point} {z : Point}
    (rooted : ∀ a b, a < b → b < 4 → 0 < orient (f a) (f b) z)
    {i p : Nat} (i4 : i < 4) (p4 : p < 4) :
    (0 < orient (f p) (f i) z → p < i) ∧ (orient (f p) (f i) z < 0 → i < p) := by
  constructor
  · intro pos
    by_contra! le
    rcases le.eq_or_lt with rfl | ip
    · simp [orient] at pos
    rw [orient_swap_first] at pos
    exact (not_lt_of_ge (rooted i p ip p4).le) (neg_pos.mp pos)
  · intro neg
    by_contra! le
    rcases le.eq_or_lt with rfl | pi
    · simp [orient] at neg
    exact (lt_asymm neg) (rooted p i pi i4)

/-- The four-chain contains the origin at index `p`. If two lines from
the origin through its old vertices cross the opposite hull at rays
straddling the ray of `z`, they cannot both preserve old secant sides. -/
theorem two_crossings_impossible {f : Nat → Point} (chain : CyclicPositive 4 f)
    {p i j : Nat} (p4 : p < 4) (i4 : i < 4) (j4 : j < 4) (ij : i ≠ j)
    (ip : i ≠ p) (jp : j ≠ p) (atP : f p = (0,0))
    {z w v : Point} (zPos : 0 < z.1) (wPos : 0 < w.1) (vPos : 0 < v.1)
    (firstAhead : (f i).1 < w.1) (secondAhead : (f j).1 < v.1)
    (iCross : orient (0,0) (f i) w = 0) (jCross : orient (0,0) (f j) v = 0)
    (left : raySlope w < raySlope z) (right : raySlope z < raySlope v)
    (rooted : ∀ a b, a < b → b < 4 → 0 < orient (f a) (f b) z)
    (iSides : ∀ a, a < 4 → a ≠ p → a ≠ i → 0 < orient (f i) (f a) w * orient (f i) (f a) z)
    (jSides : ∀ a, a < 4 → a ≠ p → a ≠ j → 0 < orient (f j) (f a) v * orient (f j) (f a) z) : False := by
  have oldNew {a : Nat} (a4 : a < 4) (ap : a ≠ p) : f a ≠ (0,0) := by
    rw [← atP]
    rcases lt_or_gt_of_ne ap with lt | gt
    · exact cyclic_points_distinct 4 (by decide) f chain a p a4 p4 lt
    · exact Ne.symm (cyclic_points_distinct 4 (by decide) f chain p a p4 a4 gt)
  have ix := x_nonzero_of_same_ray (oldNew i4 ip) wPos iCross
  have jx := x_nonzero_of_same_ray (oldNew j4 jp) vPos jCross
  have sameI := same_ray_slope ix (ne_of_gt wPos) iCross
  have sameJ := same_ray_slope jx (ne_of_gt vPos) jCross
  have detI := ray_orient ix (ne_of_gt zPos)
  have detJ := ray_orient jx (ne_of_gt zPos)
  rw [sameI] at detI
  rw [sameJ] at detJ
  have ratioI := crossing_ratio firstAhead iCross (iSides j j4 jp ij.symm)
  have ratioJ := crossing_ratio secondAhead jCross (jSides i i4 ip ij)
  have pairSame : orient (f i) (f j) (0,0) * orient (f i) (f j) z =
      orient (f j) (f i) (0,0) * orient (f j) (f i) z := by
    rw [orient_swap_first (f i) (f j) (0,0),orient_swap_first (f i) (f j) z,neg_mul_neg]
  have bothPositive : 0 < (f i).1 ↔ 0 < (f j).1 := by rw [ratioI,ratioJ,pairSame]
  have oppositeRanks : (i < p ∧ p < j) ∨ (j < p ∧ p < i) := by
    rw [← atP] at detI detJ
    rcases lt_or_gt_of_ne ix with iNeg | iPos
    · have jNeg : (f j).1 < 0 := lt_of_le_of_ne (le_of_not_gt (fun h => (lt_asymm iNeg) (bothPositive.mpr h))) jx
      have iz : orient (f p) (f i) z < 0 := by
        rw [detI]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos iNeg zPos) (sub_pos.mpr left)
      have jz : 0 < orient (f p) (f j) z := by
        rw [detJ]
        exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos jNeg zPos) (sub_neg.mpr right)
      exact Or.inl ⟨(ordering_at_positive_root rooted i4 p4).2 iz,(ordering_at_positive_root rooted j4 p4).1 jz⟩
    · have jPos := bothPositive.mp iPos
      have iz : 0 < orient (f p) (f i) z := by
        rw [detI]
        exact mul_pos (mul_pos iPos zPos) (sub_pos.mpr left)
      have jz : orient (f p) (f j) z < 0 := by
        rw [detJ]
        exact mul_neg_of_pos_of_neg (mul_pos jPos zPos) (sub_neg.mpr right)
      exact Or.inr ⟨(ordering_at_positive_root rooted j4 p4).2 jz,(ordering_at_positive_root rooted i4 p4).1 iz⟩
  have ratioNeg : orient (f i) (f j) (0,0) * orient (f i) (f j) z < 0 := by
    rw [← atP]
    rcases oppositeRanks with ⟨ip',pj'⟩ | ⟨jp',pi'⟩
    · exact mul_neg_of_neg_of_pos ((ordered_pair_relative_to_root chain (ip'.trans pj') j4 p4).1
        ⟨ip',pj'⟩) (rooted i j (ip'.trans pj') j4)
    · rw [orient_swap_first (f j),orient_swap_first (f j),neg_mul_neg]
      exact mul_neg_of_neg_of_pos ((ordered_pair_relative_to_root chain (jp'.trans pi') i4 p4).1
        ⟨jp',pi'⟩) (rooted j i (jp'.trans pi') i4)
  have iPos := ratioI.mpr ratioNeg
  have jPos := bothPositive.mp iPos
  have third : ∃ a, a < 4 ∧ a ≠ p ∧ a ≠ i ∧ a ≠ j := by
    let D := (Finset.range 4).filter (fun a => a ≠ p ∧ a ≠ i ∧ a ≠ j)
    have nonempty : D.Nonempty := by
      by_contra none
      have covered : Finset.range 4 ⊆ ({p,i,j} : Finset Nat) := by
        intro a ha
        by_contra bad
        have other : a ≠ p ∧ a ≠ i ∧ a ≠ j := by
          simpa [Finset.mem_insert,Finset.mem_singleton,not_or] using bad
        exact none ⟨a,Finset.mem_filter.mpr ⟨ha,other⟩⟩
      have le := Finset.card_le_card covered
      rw [Finset.card_range] at le
      have bound := Finset.card_le_three (a := p) (b := i) (c := j)
      omega
    obtain ⟨a,ha⟩ := nonempty
    exact ⟨a,Finset.mem_range.mp (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  obtain ⟨a,a4,ap,ai,aj⟩ := third
  have cannot_same {first : Nat} (f4 : first < 4) (fa : first ≠ a)
      (negative : orient (f first) (f a) (0,0)*orient (f first) (f a) z < 0)
      (sameSide : (first < p ∧ a < p) ∨ (p < first ∧ p < a)) : False := by
    rw [← atP] at negative
    rcases lt_or_gt_of_ne fa with lt | gt
    · have pos := (ordered_pair_relative_to_root chain lt a4 p4).2
        (sameSide.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
      exact (not_lt_of_ge (mul_pos pos (rooted first a lt a4)).le) negative
    · rw [orient_swap_first (f a),orient_swap_first (f a),neg_mul_neg] at negative
      have pos := (ordered_pair_relative_to_root chain gt f4 p4).2
        (sameSide.elim (fun h => Or.inr h.1) (fun h => Or.inl h.2))
      exact (not_lt_of_ge (mul_pos pos (rooted a first gt f4)).le) negative
  have fromI := (crossing_ratio firstAhead iCross (iSides a a4 ap ai)).mp iPos
  have fromJ := (crossing_ratio secondAhead jCross (jSides a a4 ap aj)).mp jPos
  rcases oppositeRanks with ⟨ip',pj'⟩ | ⟨jp',pi'⟩ <;> rcases lt_or_gt_of_ne ap with low | high
  · exact cannot_same i4 ai.symm fromI (Or.inl ⟨ip',low⟩)
  · exact cannot_same j4 aj.symm fromJ (Or.inr ⟨pj',high⟩)
  · exact cannot_same j4 aj.symm fromJ (Or.inl ⟨jp',low⟩)
  · exact cannot_same i4 ai.symm fromI (Or.inr ⟨pi',high⟩)

end ES79.MutualAvoidance
