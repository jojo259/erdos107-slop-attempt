import MovingCore.Geometry

/-! Boolean products of sorted mixed triple signs, after substituting the old signs. -/
namespace ES79.MovingCore

open ES8Geometry ES79.Alternating

structure Parity where
  negated : Bool
  factors : List (List Nat)
  deriving DecidableEq, Inhabited

abbrev Signs := List Nat → Bool

def Parity.negative (s : Signs) (q : Parity) : Bool :=
  q.factors.foldr (fun t acc => s t ^^ acc) q.negated

def Parity.positive (s : Signs) (q : Parity) : Bool := !(q.negative s)

def Parity.flip (q : Parity) : Parity := ⟨!q.negated, q.factors⟩

def Parity.mul (q r : Parity) : Parity := ⟨q.negated ^^ r.negated, q.factors ++ r.factors⟩

private theorem fold_factors (s : Signs) (ts : List (List Nat)) (u v : Bool) :
    ts.foldr (fun t acc => s t ^^ acc) (u ^^ v) =
      (ts.foldr (fun t acc => s t ^^ acc) u ^^ v) := by
  induction ts with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, ih, Bool.xor_assoc]

theorem Parity.negative_mul (s : Signs) (q r : Parity) :
    (q.mul r).negative s = (q.negative s ^^ r.negative s) := by
  unfold Parity.negative Parity.mul
  simp only [List.foldr_append]
  have changeLast : r.factors.foldr (fun t acc => s t ^^ acc) (q.negated ^^ r.negated) =
      (q.negated ^^ r.factors.foldr (fun t acc => s t ^^ acc) r.negated) := by
    rw [Bool.xor_comm q.negated, fold_factors, Bool.xor_comm]
  rw [changeLast, fold_factors]

theorem Parity.negative_flip (s : Signs) (q : Parity) :
    q.flip.negative s = !(q.negative s) := by
  unfold Parity.negative Parity.flip
  change q.factors.foldr _ (!q.negated) = _
  have neg (b : Bool) : (!b) = (b ^^ true) := by cases b <;> rfl
  rw [neg q.negated, fold_factors, ← neg]

theorem Parity.congr (q : Parity) {s t : Signs}
    (agree : ∀ x ∈ q.factors, s x = t x) : q.positive s = q.positive t := by
  unfold Parity.positive Parity.negative
  have fold (xs : List (List Nat)) (hx : ∀ x ∈ xs, s x = t x) :
      xs.foldr (fun x b => s x ^^ b) q.negated =
        xs.foldr (fun x b => t x ^^ b) q.negated := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, hx x (by simp), ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
  rw [fold q.factors agree]

noncomputable def realSigns (p : Nat → Point) : Signs := fun t => @decide (detOf p t < 0) (Classical.propDecidable _)

private theorem real_sign (p : Nat → Point) (t : List Nat) (nz : detOf p t ≠ 0) :
    HasSign (realSigns p t) (detOf p t) := by
  classical
  unfold realSigns
  by_cases neg : detOf p t < 0
  · simp [HasSign, neg]
  · simp [HasSign, neg, lt_of_le_of_ne (le_of_not_gt neg) (Ne.symm nz)]

def turn (coords : Array (ℤ × ℤ)) (a b c : Nat) : Parity :=
  let ts := sortLabels [a,b,c]
  let flipped := inversionParity a b c
  match ts with
  | [i,j,k] => if k < 29 then ⟨flipped ^^ decide (intTurn coords i j k < 0), []⟩
    else ⟨flipped, [ts]⟩
  | _ => ⟨false, []⟩

theorem turn_sign {coords : Array (ℤ × ℤ)} {p : Nat → Point}
    (same : SameOldSigns 29 coords p) (gp : LabelGeneral 33 p)
    {a b c : Nat} (an : a < 33) (bn : b < 33) (cn : c < 33)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    HasSign ((turn coords a b c).negative (realSigns p)) (LabelTurn p a b c) := by
  classical
  let ts := sortLabels [a,b,c]
  have perm : ts.Perm [a,b,c] := List.mergeSort_perm _ _
  have sorted : ts.SortedLT := List.sortedLE_mergeSort.sortedLT_of_nodup
    (perm.nodup_iff.mpr (by simp [ab,ac,bc]))
  have len : ts.length = 3 := perm.length_eq
  obtain ⟨i,j,k, ht⟩ : ∃ i j k, ts = [i,j,k] := by
    rcases ts with _ | ⟨i, _ | ⟨j, _ | ⟨k, tail⟩⟩⟩ <;> simp at len
    exact ⟨i,j,k,by simp [len]⟩
  have range (x : Nat) (hx : x ∈ ts) : x < 33 := by
    have member := perm.mem_iff.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> assumption
  have ineq : i < j ∧ j < k := by
    rw [ht] at sorted
    have first := List.pairwise_cons.mp sorted.pairwise
    have second := List.pairwise_cons.mp first.2
    exact ⟨first.1 j (by simp),second.1 k (by simp)⟩
  have nz : detOf p ts ≠ 0 := by
    rw [ht]
    exact gp _ _ _ (range _ (by simp [ht])) (range _ (by simp [ht])) (range _ (by simp [ht]))
      ineq.1.ne (ineq.1.trans ineq.2).ne ineq.2.ne
  have hsign := real_sign p ts nz
  have eq : (turn coords a b c).negative (realSigns p) =
      (inversionParity a b c ^^ realSigns p ts) := by
    unfold turn
    change ((match ts with
      | [i,j,k] => if k < 29 then Parity.mk (_ ^^ decide (intTurn coords i j k < 0)) []
                  else Parity.mk _ [ts]
      | _ => Parity.mk false []).negative (realSigns p)) = _
    rw [ht]
    by_cases old : k < 29
    · have oldeq : decide (intTurn coords i j k < 0) = realSigns p [i,j,k] := by
        by_cases neg : intTurn coords i j k < 0
        · simp [realSigns,detOf,neg,(same i j k ineq.1 ineq.2 old).mpr neg]
        · have realNot := mt (same i j k ineq.1 ineq.2 old).mp neg
          simp [realSigns,detOf,neg,realNot]
      simp [Parity.negative, old, oldeq]
    · simp [Parity.negative, old, Bool.xor_comm]
  rw [eq]
  change HasSign (_ ^^ realSigns p ts) (orient (p a) (p b) (p c))
  rw [det_sorted p ab ac bc]
  change HasSign (_ ^^ realSigns p ts) (if inversionParity a b c then -detOf p ts else detOf p ts)
  cases h : inversionParity a b c
  · simpa [h] using hsign
  · simpa [h] using hsign.neg

def quad (coords : Array (ℤ × ℤ)) (a b c d : Nat) : Parity :=
  ((turn coords a b c).mul (turn coords a b d)).mul (turn coords a c d) |>.mul (turn coords b c d)

def folded (coords : Array (ℤ × ℤ)) (p r a b : Nat) : Parity :=
  ((turn coords p r a).mul (turn coords p r b)).mul (turn coords p a b)

theorem positive_iff {q : Parity} {s : Signs} {x : ℝ} (h : HasSign (q.negative s) x) :
    q.positive s = true ↔ 0 < x := by
  unfold Parity.positive
  cases k : q.negative s <;> simp [HasSign, k] at h ⊢
  · exact h
  · exact h.le

theorem negative_iff {q : Parity} {s : Signs} {x : ℝ} (h : HasSign (q.negative s) x) :
    q.flip.positive s = true ↔ x < 0 := by
  have flipped : HasSign (q.flip.negative s) (-x) := by
    rw [Parity.negative_flip]
    exact h.neg
  simpa only [neg_pos] using positive_iff flipped

theorem quad_sign {coords : Array (ℤ × ℤ)} {p : Nat → Point}
    (same : SameOldSigns 29 coords p) (gp : LabelGeneral 33 p)
    {a b c d : Nat} (ab : a < b) (bc : b < c) (cd : c < d) (dn : d < 33) :
    HasSign ((quad coords a b c d).negative (realSigns p)) (quadProduct (p a) (p b) (p c) (p d)) := by
  simp only [quad, Parity.negative_mul, quadProduct]
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ab.trans bd
  have an := ad.trans dn
  have bn := bd.trans dn
  have cn := cd.trans dn
  exact (((turn_sign same gp an bn cn ab.ne ac.ne bc.ne).mul
    (turn_sign same gp an bn dn ab.ne ad.ne bd.ne)).mul
    (turn_sign same gp an cn dn ac.ne ad.ne cd.ne)).mul
    (turn_sign same gp bn cn dn bc.ne bd.ne cd.ne)

theorem folded_sign {coords : Array (ℤ × ℤ)} {p : Nat → Point}
    (same : SameOldSigns 29 coords p) (gp : LabelGeneral 33 p)
    {i r a b : Nat} (ii : i < 33) (ri : r < 33) (ai : a < 33) (bi : b < 33)
    (ir : i ≠ r) (ia : i ≠ a) (ib : i ≠ b) (ra : r ≠ a) (rb : r ≠ b) (ab : a ≠ b) :
    HasSign ((folded coords i r a b).negative (realSigns p))
      (LabelTurn p i r a * LabelTurn p i r b * LabelTurn p i a b) := by
  simp only [folded, Parity.negative_mul]
  exact ((turn_sign same gp ii ri ai ir ia ra).mul (turn_sign same gp ii ri bi ir ib rb)).mul
    (turn_sign same gp ii ai bi ia ib ab)

end ES79.MovingCore
