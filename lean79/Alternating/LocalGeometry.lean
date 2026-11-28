import Alternating.Signs
import Alternating.EvenSeven

/-! Applying the nine-point sign census to real points. -/
namespace ES79.Alternating

open ES8Geometry

def GeneralOn (p : Nat → Point) (n : Nat) : Prop :=
  Set.InjOn p {i | i < n} ∧
    ∀ a b c, a < n → b < n → c < n → a ≠ b → a ≠ c → b ≠ c →
      orient (p a) (p b) (p c) ≠ 0

def TwoColorPositive (p : Nat → Point) (m : Nat) : Prop :=
  ∀ a b c, a < b → b < c → c < 3*m → (colorsOf m [a,b,c]).length ≠ 3 →
    0 < orient (p a) (p b) (p c)

private noncomputable def signFlag (x : ℝ) : Bool := @decide (x < 0) (Classical.propDecidable _)

private theorem signFlag_spec {x : ℝ} (nonzero : x ≠ 0) : HasSign (signFlag x) x := by
  classical
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · simp [HasSign, signFlag, negative]
  · simp [HasSign, signFlag, not_lt_of_ge positive.le, positive]

noncomputable def actualFlags (p : Nat → Point) : List Bool :=
  rainbowTriples.map (signFlag ∘ detOf p)

private theorem hasSign_after_flip (bit flip : Bool) {x : ℝ} (h : HasSign bit x) :
    HasSign (bit ^^ flip) (if flip then -x else x) := by
  cases flip
  · simpa using h
  · simpa using h.neg

theorem increasing_flags (p : Nat → Point) (general : GeneralOn p 9)
    (two : TwoColorPositive p 3) (a b c : Nat)
    (ab : a < b) (bc : b < c) (bound : c < 9) :
    HasSign (flagNegative (actualFlags p) [a,b,c]) (orient (p a) (p b) (p c)) := by
  have triple : [a,b,c] ∈ choices 3 (List.range 9) := by
    have sorted : ([a,b,c] : List Nat).SortedLT :=
      (show ([a,b,c] : List Nat).Pairwise (· < ·) from by
        simp [List.pairwise_cons, ab, bc, lt_trans ab bc]).sortedLT
    apply choices_of_sorted_subset (List.sortedLT_range _) sorted (fun i hi => ?_) rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at hi ⊢
    rcases hi with rfl | rfl | rfl <;> omega
  by_cases rainbow : (colorsOf 3 [a,b,c]).length = 3
  · have mem : [a,b,c] ∈ rainbowTriples := List.mem_filter.mpr ⟨triple, by simp [rainbow]⟩
    simpa [flagNegative, actualFlags, List.getElem?_map, List.getElem?_idxOf mem, detOf] using
      signFlag_spec (general.2 a b c (by omega) (by omega) bound
        (ne_of_lt ab) (ne_of_lt (lt_trans ab bc)) (ne_of_lt bc))
  · have outside : ¬ [a,b,c] ∈ rainbowTriples := by simp [rainbowTriples, rainbow]
    have missing : rainbowTriples[rainbowTriples.idxOf [a,b,c]]? = none :=
      List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt (mt List.idxOf_lt_length_iff.mp outside))
    simpa [flagNegative, actualFlags, List.getElem?_map, missing, HasSign] using
      two a b c ab bc (by omega) rainbow

private theorem sorted_flag_sign (p : Nat → Point) (general : GeneralOn p 9)
    (two : TwoColorPositive p 3) {a b c : Nat} (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    HasSign (flagNegative (actualFlags p) (sortLabels [a,b,c])) (detOf p (sortLabels [a,b,c])) := by
  let raw := [a,b,c]
  let increasing := sortLabels raw
  have perm : increasing.Perm raw := List.mergeSort_perm _ _
  have size : increasing.length = 3 := perm.length_eq
  have within : ∀ x ∈ increasing, x < 9 := by
    intro x hx
    have which := perm.mem_iff.mp hx
    simp only [raw, List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl <;> assumption
  have rawDistinct : raw.Nodup := by simp [raw,ab,ac,bc]
  have nondecreasing : increasing.SortedLE := List.sortedLE_mergeSort
  have order := (nondecreasing.sortedLT_of_nodup (perm.nodup_iff.mpr rawDistinct)).pairwise
  change HasSign (flagNegative (actualFlags p) increasing) (detOf p increasing)
  obtain ⟨i,j,k, listed⟩ := List.length_eq_three.mp size
  rw [listed] at within order ⊢
  simp [List.pairwise_cons] at order
  exact increasing_flags p general two i j k order.1.1 order.2 (within k (by simp))

theorem factor_has_sign (p : Nat → Point) (general : GeneralOn p 9)
    (two : TwoColorPositive p 3) {a b c : Nat} (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (flipped : Bool) :
    ∃ bit, (localFactor a b c flipped).eval (actualFlags p) = some bit ∧
      HasSign bit (if flipped then -orient (p a) (p b) (p c) else orient (p a) (p b) (p c)) := by
  let sorted := sortLabels [a,b,c]
  let key := rainbowTriples.idxOf sorted
  let negative := flagNegative (actualFlags p) sorted
  let parity := inversionParity a b c
  use (negative ^^ parity) ^^ flipped
  constructor
  · change ((⟨if key < rainbowTriples.length then some key else none, parity ^^ flipped⟩ :
      LocalFactor).eval (actualFlags p)) = some ((negative ^^ parity) ^^ flipped)
    by_cases member : key < rainbowTriples.length
    · have bound : key < (actualFlags p).length := by simpa [actualFlags] using member
      rw [if_pos member]
      simp [LocalFactor.eval, negative, flagNegative, key, List.getElem?_eq_getElem bound]
    · have outside : (actualFlags p)[key]? = none :=
        List.getElem?_eq_none_iff.mpr (by simpa [actualFlags] using Nat.le_of_not_lt member)
      rw [if_neg member]
      simp [LocalFactor.eval, negative, flagNegative, show rainbowTriples.idxOf sorted = key from rfl,
        outside]
  · have signs := sorted_flag_sign p general two ha hb hc ab ac bc
    have oriented := hasSign_after_flip negative parity signs
    rw [← det_sorted p ab ac bc] at oriented
    exact hasSign_after_flip (negative ^^ parity) flipped oriented

private def TermSign (flags : List Bool) (term : List LocalFactor) (value : ℝ) : Prop :=
  ∃ bit, evalTerm flags term = some bit ∧ HasSign bit value

private theorem term_single {flags : List Bool} {f : LocalFactor} {x : ℝ}
    (given : ∃ bit, f.eval flags = some bit ∧ HasSign bit x) : TermSign flags [f] x := by
  obtain ⟨bit, eval, sign⟩ := given
  exact ⟨bit, by simp [evalTerm, eval], sign⟩

private theorem term_pair {flags : List Bool} {f g : LocalFactor} {x y : ℝ}
    (first : ∃ bit, f.eval flags = some bit ∧ HasSign bit x)
    (second : ∃ bit, g.eval flags = some bit ∧ HasSign bit y) : TermSign flags [f,g] (x*y) := by
  obtain ⟨a, evalA, signA⟩ := first
  obtain ⟨b, evalB, signB⟩ := second
  exact ⟨a ^^ b, by simp [evalTerm, evalA, evalB], signA.mul signB⟩

private theorem sign_of_sum {xs : List ℝ} (nonempty : xs ≠ []) {bit : Bool}
    (signs : ∀ x ∈ xs, HasSign bit x) : HasSign bit xs.sum := by
  induction xs with
  | nil => exact False.elim (nonempty rfl)
  | cons x xs ih =>
    have head := signs x (by simp)
    by_cases empty : xs = []
    · simpa [empty] using head
    have tail := ih empty (fun y hy => signs y (by simp [hy]))
    cases bit
    · exact add_pos head tail
    · exact add_neg head tail

private theorem accepted_of_zero_sum {flags : List Bool} {rule : LocalRule} {xs : List ℝ}
    (sound : List.Forall₂ (TermSign flags) rule xs) (nonempty : xs ≠ []) (zero : xs.sum = 0) :
    violated flags rule = false := by
  have transfer (bit : Bool) (all : ∀ t ∈ rule, evalTerm flags t = some bit) :
      ∀ x ∈ xs, HasSign bit x := by
    clear nonempty zero
    induction sound with
    | nil => simp
    | @cons t x ts rest signed pairwise ih =>
      intro y mem
      rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨other, otherEval, otherSign⟩ := signed
        have eq := Option.some.inj (otherEval.symm.trans (all _ (by simp)))
        exact eq ▸ otherSign
      · apply ih (fun z hz => all z (by simp [hz])) y mem
  cases detected : violated flags rule with
  | false => rfl
  | true =>
    exfalso
    simp only [violated, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at detected
    rcases detected with all | all
    · exact (sign_of_sum nonempty (transfer false all)).nonzero zero
    · exact (sign_of_sum nonempty (transfer true all)).nonzero zero

private theorem actual_affine (p : Nat → Point) (general : GeneralOn p 9)
    (two : TwoColorPositive p 3) {a b c d : Nat} (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : d < 9) : violated (actualFlags p) (affineRule a b c d) = false := by
  have signs {i j k : Nat} (ij : i < j) (jk : j < k) (hk : k < 9) (flip : Bool) :=
    term_single (factor_has_sign p general two (by omega) (by omega) hk
      (ne_of_lt ij) (ne_of_lt (lt_trans ij jk)) (ne_of_lt jk) flip)
  have h₁ := signs ab bc (by omega) false
  have h₂ := signs ab (lt_trans bc cd) bound true
  have h₃ := signs (lt_trans ab bc) cd bound false
  have h₄ := signs bc cd bound true
  refine accepted_of_zero_sum (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))) (by simp) ?_
  simp
  linarith only [affine_sum (p a) (p b) (p c) (p d)]

private theorem actual_plucker (p : Nat → Point) (general : GeneralOn p 9)
    (two : TwoColorPositive p 3) {i a b c d : Nat}
    (distinct : ([i,a,b,c,d] : List Nat).Nodup)
    (bounds : ∀ v ∈ [i,a,b,c,d], v < 9) :
    violated (actualFlags p) (pluckerRule i a b c d) = false := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at distinct
  obtain ⟨⟨ia,ib,ic,id⟩, ⟨ab,ac,ad⟩, ⟨bc,bd⟩, cd⟩ := distinct
  have signs {x y : Nat} (hx : x ∈ [i,a,b,c,d]) (hy : y ∈ [i,a,b,c,d])
      (ix : i ≠ x) (iy : i ≠ y) (xy : x ≠ y) (flip : Bool) :=
    factor_has_sign p general two (bounds i (by simp)) (bounds x hx) (bounds y hy) ix iy xy flip
  have h₁ := term_pair (signs (by simp) (by simp) ia ib ab false)
    (signs (by simp) (by simp) ic id cd false)
  have h₂ := term_pair (signs (by simp) (by simp) ia ic ac true)
    (signs (by simp) (by simp) ib id bd false)
  have h₃ := term_pair (signs (by simp) (by simp) ia id ad false)
    (signs (by simp) (by simp) ib ic bc false)
  refine accepted_of_zero_sum (.cons h₁ (.cons h₂ (.cons h₃ .nil))) (by simp) ?_
  simp
  linarith only [grassmann_plucker (p i) (p a) (p b) (p c) (p d)]

theorem actual_identities (p : Nat → Point) (general : GeneralOn p 9)
    (two : TwoColorPositive p 3) (rule : LocalRule) (member : rule ∈ localRules) :
    violated (actualFlags p) rule = false := by
  unfold localRules at member
  rcases List.mem_append.mp member with affine | plucker
  · obtain ⟨quad, hm, someRule⟩ := List.mem_filterMap.mp affine
    obtain ⟨a,b,c,d,rfl,ab,bc,cd,_,_,_,hd⟩ := four_indices_of_mem_choices (List.sortedLT_range _) hm
    cases someRule
    exact actual_affine p general two ab bc cd (List.mem_range.mp hd)
  · obtain ⟨five, hm, chosen⟩ := List.mem_flatMap.mp plucker
    obtain ⟨i, hi, someRule⟩ := List.mem_filterMap.mp chosen
    have subset := (mem_choices.mp hm).1
    have nodup := (List.sortedLT_range 9).nodup.sublist subset
    have original := (List.perm_cons_erase hi).symm
    generalize shape : five.erase i = tail at someRule original
    rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;> simp at someRule
    subst rule
    apply actual_plucker p general two (original.nodup_iff.mpr nodup)
    intro v hv
    exact List.mem_range.mp (subset.subset (original.mem_iff.mp hv))

theorem hasConvexHeptagon_mono {X Y : Set Point} (subset : X ⊆ Y) :
    ES7Geometry.HasConvexHeptagon X → ES7Geometry.HasConvexHeptagon Y := by
  rintro ⟨poly,card,within,convex⟩
  exact ⟨poly,card,within.trans subset,convex⟩

def searchEvenQuad (negative : List Nat → Bool) (quad : List Nat) : Bool :=
  !(choices 3 quad |>.foldl (fun odd triple => odd ^^ negative triple) false)

private theorem real_even_quad (p : Nat → Point) (n : Nat) (negative : List Nat → Bool)
    (signs : ∀ a b c, a < b → b < c → c < n →
      HasSign (negative [a,b,c]) (orient (p a) (p b) (p c)))
    {a b c d : Nat} (ab : a < b) (bc : b < c) (cd : c < d) (bound : d < n)
    (even : searchEvenQuad negative [a,b,c,d] = true) :
    0 < quadProduct (p a) (p b) (p c) (p d) := by
  have parity : (((negative [a,b,c] ^^ negative [a,b,d]) ^^
      negative [a,c,d]) ^^ negative [b,c,d]) = false := by
    unfold searchEvenQuad at even
    rw [show choices 3 [a,b,c,d] = [[a,b,c],[a,b,d],[a,c,d],[b,c,d]] from rfl] at even
    simpa using even
  have abc := signs a b c ab bc (by omega)
  have abd := signs a b d ab (lt_trans bc cd) bound
  have acd := signs a c d (lt_trans ab bc) cd bound
  have bcd := signs b c d bc cd bound
  have sign := ((abc.mul abd).mul acd).mul bcd
  rw [parity] at sign
  exact sign

theorem no_even_seven (p : Nat → Point) (n : Nat) (general : GeneralOn p n)
    (negative : List Nat → Bool)
    (signs : ∀ a b c, a < b → b < c → c < n →
      HasSign (negative [a,b,c]) (orient (p a) (p b) (p c)))
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (p '' {i | i < n}))
    (seven : List Nat) (member : seven ∈ choices 7 (List.range n)) :
    (choices 4 seven).all (searchEvenQuad negative) = false := by
  obtain ⟨chosen, size⟩ := mem_choices.mp member
  have sorted : seven.SortedLT := ((List.sortedLT_range n).pairwise.sublist chosen).sortedLT
  have within (i : Nat) (mem : i ∈ seven) : i < n :=
    List.mem_range.mp (chosen.subset mem)
  cases flag : (choices 4 seven).all (searchEvenQuad negative) with
  | false => rfl
  | true =>
    exfalso
    apply avoid
    apply hasConvexHeptagon_mono (Set.image_mono (fun i hi => within i hi))
    refine heptagon_of_positive_increasing_quads p seven sorted size ?_ ?_ ?_
    · intro i hi j hj
      exact general.1 (within i hi) (within j hj)
    · intro i hi j hj k hk
      exact general.2 i j k (within i hi) (within j hj) (within k hk)
    · intro a ha b hb c hc d hd ab bc cd
      apply real_even_quad p n negative signs ab bc cd (within d hd)
      apply List.all_eq_true.mp flag
      refine choices_of_sorted_subset sorted ?_ ?_ rfl
      · exact (show ([a,b,c,d] : List Nat).Pairwise (· < ·) from by
          simp [List.pairwise_cons, ab, bc, cd, lt_trans ab bc, lt_trans bc cd,
            lt_trans ab (lt_trans bc cd)]).sortedLT
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> assumption

private theorem actual_avoids (p : Nat → Point) (general : GeneralOn p 9)
    (two : TwoColorPositive p 3) (avoid : ¬ ES7Geometry.HasConvexHeptagon (p '' {i | i < 9}))
    (seven : List Nat) (member : seven ∈ choices 7 (List.range 9)) :
    flagEvenSeven (actualFlags p) seven = false :=
  no_even_seven p 9 general (flagNegative (actualFlags p)) (increasing_flags p general two)
    avoid seven member

theorem local_sign_model (p : Nat → Point) (general : GeneralOn p 9) (two : TwoColorPositive p 3)
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (p '' {i | i < 9})) :
    ∃ middle < 3, ∀ a b c, a < b → b < c → c < 9 →
      HasSign (negativeTurn 3 (fun _ => middle) [a,b,c]) (orient (p a) (p b) (p c)) := by
  obtain ⟨middle,bound,yes⟩ := classified_local_flags (actualFlags p) (by simp [actualFlags])
    (actual_identities p general two) (actual_avoids p general two avoid)
  refine ⟨middle,bound,fun a b c ab bc hc => ?_⟩
  have sign := increasing_flags p general two a b c ab bc hc
  rw [yes] at sign
  have triple : [a,b,c] ∈ choices 3 (List.range 9) := by
    apply choices_of_sorted_subset (List.sortedLT_range _)
    · exact (show ([a,b,c] : List Nat).Pairwise (· < ·) from by
        simp [List.pairwise_cons, ab, bc, lt_trans ab bc]).sortedLT
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> omega
    · rfl
  by_cases rainbow : (colorsOf 3 [a,b,c]).length = 3
  · have mem : [a,b,c] ∈ rainbowTriples := List.mem_filter.mpr ⟨triple, by simp [rainbow]⟩
    simpa [flagNegative, templateFlags, List.getElem?_map, List.getElem?_idxOf mem] using sign
  · simpa [negativeTurn, rainbow, HasSign] using two a b c ab bc (by omega) rainbow

end ES79.Alternating
