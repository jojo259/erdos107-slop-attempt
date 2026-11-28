import MovingCore.Signs
import ES7Subset

/-! A sparse input is accepted only if its literals cover a valid geometric clause. -/
namespace ES79.MovingCore

open ES8Geometry ES79.Alternating

inductive Reason where
  | tautology
  | circuit (reverse : Bool) (a b c d : Nat)
  | transitivity (reverse : Bool) (pivot reference a b c : Nat)
  | seven (word : List Nat)

private def holds (s : Signs) (clause : List Parity) : Prop :=
  ∃ q ∈ clause, q.positive s = true

private def covers (clause expected : List Parity) : Bool :=
  expected.all fun atom => decide (atom = ⟨true,[]⟩ ∨ atom ∈ clause)

private theorem covers_sound {s : Signs} {clause expected : List Parity}
    (check : covers clause expected = true) (good : holds s expected) : holds s clause := by
  obtain ⟨q,hq,trueLit⟩ := good
  have member := of_decide_eq_true (List.all_eq_true.mp check q hq)
  rcases member with rfl | member
  · contradiction
  · exact ⟨q,member,trueLit⟩

private def supports (clause : List Parity) : List (List Nat) :=
  (clause.flatMap Parity.factors).eraseDups

private def truthTable (clause : List Parity) : List (List Nat) → Signs → Bool
  | [], s => clause.any (Parity.positive s)
  | atom::rest, s =>
    truthTable clause rest (Function.update s atom false) &&
      truthTable clause rest (Function.update s atom true)

private theorem truthTable_sound {clause : List Parity} {s t : Signs}
    {keys : List (List Nat)} (ok : truthTable clause keys s = true)
    (agree : ∀ x ∈ supports clause, x ∉ keys → s x = t x) : holds t clause := by
  induction keys generalizing s with
  | nil =>
    obtain ⟨q,hq,pass⟩ := List.any_eq_true.mp ok
    refine ⟨q,hq,?_⟩
    rw [← Parity.congr q (fun x hx => agree x ?_ (by simp)),pass]
    simp only [supports, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨q,hq,hx⟩
  | cons x rest ih =>
    have ok' : truthTable clause rest (Function.update s x (t x)) = true := by
      have branches := Bool.and_eq_true_iff.mp ok
      cases h : t x
      · simpa only [h] using branches.1
      · simpa only [h] using branches.2
    refine ih ok' (fun z hz outside => ?_)
    by_cases equal : z = x
    · subst z
      simp
    · rw [Function.update_of_ne equal]
      exact agree z hz (by simp [equal,outside])

private def circuitClause (coords : Array (ℤ × ℤ)) (reverse : Bool) (a b c d : Nat) : List Parity :=
  let row := [turn coords a b c, (turn coords a b d).flip,
    turn coords a c d, (turn coords b c d).flip]
  if reverse then row.map Parity.flip else row

private def foldedClause (coords : Array (ℤ × ℤ)) (reverse : Bool) (i r a b c : Nat) : List Parity :=
  let x := folded coords i r a b
  let y := folded coords i r b c
  let z := folded coords i r a c
  if reverse then [x,y,z.flip] else [x.flip,y.flip,z]

private def quadAtom (coords : Array (ℤ × ℤ)) : List Nat → Parity
  | [a,b,c,d] => quad coords a b c d
  | _ => ⟨true,[]⟩

private def oldQuad (word : List Nat) : Bool := word.all (· < 29)

def checkClause (coords : Array (ℤ × ℤ)) (clause : List Parity) : Reason → Bool
  | .tautology => (supports clause).length ≤ 4 && truthTable clause (supports clause) (fun _ => false)
  | .circuit reverse a b c d =>
    decide (a < b ∧ b < c ∧ c < d ∧ d < 33) && covers clause (circuitClause coords reverse a b c d)
  | .transitivity reverse i r a b c =>
    decide (([i,r,a,b,c] : List Nat).Nodup ∧ i < 33 ∧ r < 33 ∧ a < 33 ∧ b < 33 ∧ c < 33) &&
      covers clause (foldedClause coords reverse i r a b c)
  | .seven word =>
    decide (word.SortedLT ∧ word.length = 7 ∧ ∀ x ∈ word, x < 33) &&
      ((choices 4 word).filter oldQuad).all (fun q => decide (quadAtom coords q = ⟨false,[]⟩)) &&
      covers clause (((choices 4 word).filter (fun q => !oldQuad q)).map fun q => (quadAtom coords q).flip)

private theorem circuitClause_sound {coords : Array (ℤ × ℤ)} {p : Nat → Point}
    (same : SameOldSigns 29 coords p) (gp : LabelGeneral 33 p)
    (reverse : Bool) {a b c d : Nat} (ab : a < b) (bc : b < c) (cd : c < d) (dn : d < 33) :
    holds (realSigns p) (circuitClause coords reverse a b c d) := by
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ab.trans bd
  have an := ad.trans dn
  have bn := bd.trans dn
  have cn := cd.trans dn
  have abc := turn_sign same gp an bn cn ab.ne ac.ne bc.ne
  have abd := turn_sign same gp an bn dn ab.ne ad.ne bd.ne
  have acd := turn_sign same gp an cn dn ac.ne ad.ne cd.ne
  have bcd := turn_sign same gp bn cn dn bc.ne bd.ne cd.ne
  have signs := circuit_signs (p a) (p b) (p c) (p d) abc.nonzero
  have flip_flip (q : Parity) : q.flip.flip = q := by cases q; simp [Parity.flip]
  cases reverse
  · simp only [circuitClause, Bool.false_eq_true, if_false, holds, List.exists_mem_cons_iff,
      List.not_mem_nil, false_and, exists_false, or_false, positive_iff abc, negative_iff abd,
      positive_iff acd, negative_iff bcd]
    exact signs.1
  · simp only [circuitClause, if_true, List.map_cons, List.map_nil, flip_flip, holds,
      List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false,
      negative_iff abc, positive_iff abd, negative_iff acd, positive_iff bcd]
    exact signs.2

private theorem foldedClause_sound {coords : Array (ℤ × ℤ)} {p : Nat → Point}
    (same : SameOldSigns 29 coords p) (gp : LabelGeneral 33 p)
    (reverse : Bool) {i r a b c : Nat} (distinct : ([i,r,a,b,c] : List Nat).Nodup)
    (ii : i < 33) (ri : r < 33) (ai : a < 33) (bi : b < 33) (ci : c < 33) :
    holds (realSigns p) (foldedClause coords reverse i r a b c) := by
  have ⟨⟨ir,ia,ib,ic⟩,⟨ra,rb,rc⟩,⟨ab,ac⟩,bc⟩ :
      (i ≠ r ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c) ∧ (r ≠ a ∧ r ≠ b ∧ r ≠ c) ∧
        (a ≠ b ∧ a ≠ c) ∧ b ≠ c := by simpa [List.nodup_cons] using distinct
  have x := folded_sign same gp ii ri ai bi ir ia ib ra rb ab
  have y := folded_sign same gp ii ri bi ci ir ib ic rb rc bc
  have z := folded_sign same gp ii ri ai ci ir ia ic ra rc ac
  have trans := folded_transitivity (p i) (p r) (p a) (p b) (p c)
    (gp i r a ii ri ai ir ia ra) (gp i r b ii ri bi ir ib rb) (gp i r c ii ri ci ir ic rc)
  cases reverse
  · simp only [foldedClause, Bool.false_eq_true, if_false, holds, List.exists_mem_cons_iff,
      List.not_mem_nil, false_and, exists_false, or_false, negative_iff x, negative_iff y, positive_iff z]
    rcases lt_or_gt_of_ne x.nonzero with xNeg | xPos
    · exact Or.inl xNeg
    rcases lt_or_gt_of_ne y.nonzero with yNeg | yPos
    · exact Or.inr (Or.inl yNeg)
    exact Or.inr (Or.inr (trans.1 xPos yPos))
  · simp only [foldedClause, if_true, holds, List.exists_mem_cons_iff, List.not_mem_nil, false_and,
      exists_false, or_false, positive_iff x, positive_iff y, negative_iff z]
    rcases lt_or_gt_of_ne x.nonzero with xNeg | xPos
    · rcases lt_or_gt_of_ne y.nonzero with yNeg | yPos
      · exact Or.inr (Or.inr (trans.2 xNeg yNeg))
      · exact Or.inr (Or.inl yPos)
    exact Or.inl xPos

private theorem sevenClause_sound {coords : Array (ℤ × ℤ)} {p : Nat → Point}
    (same : SameOldSigns 29 coords p) (gp : LabelGeneral 33 p) (inj : Set.InjOn p {i | i < 33})
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (p '' {i | i < 33}))
    {word : List Nat} (sorted : word.SortedLT) (size : word.length = 7) (range : ∀ x ∈ word, x < 33)
    (old : ∀ q ∈ (choices 4 word).filter oldQuad, quadAtom coords q = ⟨false,[]⟩) :
    holds (realSigns p) (((choices 4 word).filter (fun q => !oldQuad q)).map fun q => (quadAtom coords q).flip) := by
  by_contra noClause
  apply avoid
  apply ES7Subset.heptagon_mono _ _ (Set.image_mono range)
  refine heptagon_of_positive_increasing_quads p word sorted size
    (fun i hi j hj => inj (range i hi) (range j hj))
    (fun i hi j hj k hk => gp i j k (range i hi) (range j hj) (range k hk)) ?_
  intro a ha b hb c hc d hd ab bc cd
  have hq : [a,b,c,d] ∈ choices 4 word := by
    apply choices_of_sorted_subset sorted
    · exact List.sortedLT_iff_pairwise.mpr (by simp [List.pairwise_cons,ab,bc,cd,ab.trans bc,bc.trans cd,ab.trans (bc.trans cd)])
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
    · rfl
  have realized := quad_sign same gp ab bc cd (range d hd)
  cases hOld : oldQuad [a,b,c,d]
  · rcases lt_or_gt_of_ne realized.nonzero with negative | positive
    · exfalso
      apply noClause
      refine ⟨(quad coords a b c d).flip, List.mem_map.mpr ⟨[a,b,c,d],?_,rfl⟩,
        (negative_iff realized).mpr negative⟩
      exact List.mem_filter.mpr ⟨hq,by simp [hOld]⟩
    · exact positive
  · apply (positive_iff realized).mp
    change (quadAtom coords [a,b,c,d]).positive (realSigns p) = true
    rw [old _ (List.mem_filter.mpr ⟨hq,hOld⟩)]
    rfl

theorem checkClause_sound {coords : Array (ℤ × ℤ)} {p : Nat → Point}
    (same : SameOldSigns 29 coords p) (gp : LabelGeneral 33 p) (inj : Set.InjOn p {i | i < 33})
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (p '' {i | i < 33}))
    {clause : List Parity} {reason : Reason} (ok : checkClause coords clause reason = true) :
    ∃ q ∈ clause, q.positive (realSigns p) = true := by
  cases reason with
  | tautology =>
    exact truthTable_sound (s := fun _ => false) (t := realSigns p)
      (Bool.and_eq_true_iff.mp ok).2 (fun _ hx absent => (absent hx).elim)
  | circuit reverse a b c d =>
    obtain ⟨range, coverage⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ab,bc,cd,dn⟩ := of_decide_eq_true range
    exact covers_sound coverage (circuitClause_sound same gp reverse ab bc cd dn)
  | transitivity reverse i r a b c =>
    obtain ⟨range, coverage⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨nd,ii,ri,ai,bi,ci⟩ := of_decide_eq_true range
    exact covers_sound coverage (foldedClause_sound same gp reverse nd ii ri ai bi ci)
  | seven word =>
    obtain ⟨first, coverage⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨wordData,old⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨sorted,size,range⟩ := of_decide_eq_true wordData
    exact covers_sound coverage (sevenClause_sound same gp inj avoid sorted size range
      (fun q hq => of_decide_eq_true (List.all_eq_true.mp old q hq)))

end ES79.MovingCore
