import Alternating.Phase
import Mathlib.Data.List.NodupEquivFin

/-! A cyclic labelling of any pairwise alternating family. -/
namespace ES79.Alternating

open ES8Geometry

abbrev Triangle := Fin 3 → Point

def CCW {n : Nat} (p : Fin n → Point) : Prop :=
  ∀ i j k, i < j → j < k → 0 < orient (p i) (p j) (p k)

def shiftTriangle (u : Triangle) (shift : Fin 3) : Triangle := fun i => u (i + shift)

private def pairIndices (offset : Fin 3) : Fin 6 → Sum (Fin 3) (Fin 3) :=
  ![.inl 0, .inr offset, .inl 1, .inr (1 + offset), .inl 2, .inr (2 + offset)]

def phaseWord (u v : Triangle) (offset : Fin 3) : Fin 6 → Point :=
  Sum.elim u v ∘ pairIndices offset

/-- The triangle labels increase counterclockwise. A cyclic shift of the
second triangle gives the counterclockwise alternating hexagon. -/
def Alternates (u v : Triangle) : Prop := ∃ offset, CCW (phaseWord u v offset)

def Precedes (u v : Triangle) : Prop := CCW (phaseWord u v 0)

private theorem rotate_ccw_six {p : Fin 6 → Point} (ccw : CCW p) (shift : Fin 6) :
    CCW (fun i => p (i + shift)) := by
  intro i j k ij jk
  have cases : (i + shift < j + shift ∧ j + shift < k + shift) ∨
      (j + shift < k + shift ∧ k + shift < i + shift) ∨
      (k + shift < i + shift ∧ i + shift < j + shift) := by
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have hs := shift.isLt
    simp only [Fin.lt_def, Fin.val_add] at ij jk ⊢
    omega
  rcases cases with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ccw _ _ _ h₁ h₂
  · rw [orient_rotate]
    exact ccw _ _ _ h₁ h₂
  · rw [orient_rotate, orient_rotate]
    exact ccw _ _ _ h₁ h₂

private def doubleSlot (s : Fin 3) : Fin 6 := ⟨2 * s.val, by have := s.isLt; omega⟩

private theorem shifted_indices :
    ∀ s t offset : Fin 3, ∀ i : Fin 6,
      (pairIndices (s + offset - t) i).map (· + s) (· + t) =
        pairIndices offset (i + doubleSlot s) := by native_decide

theorem alternates_shift (u v : Triangle) (s t : Fin 3) (alt : Alternates u v) :
    Alternates (shiftTriangle u s) (shiftTriangle v t) := by
  obtain ⟨offset, ccw⟩ := alt
  use s + offset - t
  have same : phaseWord (shiftTriangle u s) (shiftTriangle v t) (s + offset - t) =
      fun i => phaseWord u v offset (i + doubleSlot s) := by
    funext i
    have idx := shifted_indices s t offset i
    rw [phaseWord, phaseWord, Function.comp_apply, Function.comp_apply, ← idx]
    cases pairIndices (s + offset - t) i <;> rfl
  rw [same]
  exact rotate_ccw_six ccw _

private theorem phase_one_rotation :
    ∀ i : Fin 6, (pairIndices 0 i).swap = pairIndices 1 (i + 5) := by native_decide

private theorem phase_one_flip {u v : Triangle} (phase : CCW (phaseWord u v 1)) : Precedes v u := by
  have same : phaseWord v u 0 = fun i => phaseWord u v 1 (i + 5) := by
    funext i
    simp only [phaseWord, Function.comp_apply, ← phase_one_rotation]
    cases pairIndices 0 i <;> rfl
  rw [Precedes, same]
  exact rotate_ccw_six phase 5

private def threePoints (a b c : Triangle) (i : Nat) : Point :=
  let row : Fin 3 := ⟨i / 3 % 3, by omega⟩
  if i % 3 = 0 then a row else if i % 3 = 1 then b row else c row

theorem cyclic_on_of_ccw_six {p : Nat → Point} {word : List Nat} {q : Fin 6 → Point}
    (length : word.length = 6) (same : ∀ i : Fin 6, p (word[i.val]?.getD 0) = q i)
    (ccw : CCW q) : CyclicOn p word := by
  intro i j k ij jk hk
  have hi := same ⟨i, by omega⟩
  have hj := same ⟨j, by omega⟩
  have ht := same ⟨k, by omega⟩
  dsimp only at hi hj ht
  change 0 < orient (p (word[i]?.getD 0)) (p (word[j]?.getD 0)) (p (word[k]?.getD 0))
  rw [hi, hj, ht]
  exact ccw _ _ _ ij jk

theorem precedes_total_of_alignment (a b c : Triangle) (ab : Precedes a b) (ac : Precedes a c)
    (bc : Alternates b c) : Precedes b c ∨ Precedes c b := by
  obtain ⟨offset, ccw⟩ := bc
  fin_cases offset
  · exact Or.inl ccw
  · exact Or.inr (phase_one_flip ccw)
  · exfalso
    apply impossible_third_phase (threePoints a b c)
    · exact cyclic_on_of_ccw_six rfl (by intro i; fin_cases i <;> rfl) ab
    · exact cyclic_on_of_ccw_six rfl (by intro i; fin_cases i <;> rfl) ac
    · exact cyclic_on_of_ccw_six rfl (by intro i; fin_cases i <;> rfl) ccw

theorem precedes_asymm (a b : Triangle) (ab : Precedes a b) (ba : Precedes b a) : False := by
  have h₁ : 0 < orient (a 0) (b 0) (a 1) := ab 0 1 2 (by decide) (by decide)
  have h₂ : 0 < orient (b 0) (a 0) (a 1) := ba 0 1 3 (by decide) (by decide)
  rw [orient_swap_first] at h₂
  linarith

theorem precedes_acyclic (a b c : Triangle) (ab : Precedes a b) (bc : Precedes b c)
    (ca : Precedes c a) : False := by
  apply impossible_precedence_cycle (threePoints a b c)
  · exact cyclic_on_of_ccw_six rfl (by intro i; fin_cases i <;> rfl) ab
  · exact cyclic_on_of_ccw_six rfl (by intro i; fin_cases i <;> rfl) bc
  · exact cyclic_on_of_ccw_six rfl (by intro i; fin_cases i <;> rfl) ca

private theorem aligned_indices :
    ∀ offset : Fin 3, ∀ i : Fin 6, (pairIndices 0 i).map id (· + offset) = pairIndices offset i := by
  native_decide

private theorem precedes_of_phase (u v : Triangle) (offset : Fin 3)
    (ccw : CCW (phaseWord u v offset)) : Precedes u (shiftTriangle v offset) := by
  have same : phaseWord u (shiftTriangle v offset) 0 = phaseWord u v offset := by
    funext i
    simp only [phaseWord, Function.comp_apply, ← aligned_indices offset i]
    cases pairIndices 0 i <;> rfl
  rwa [Precedes, same]

theorem exists_aligned {n : Nat} (p : Fin n → Triangle) (ref : Fin n)
    (pairs : ∀ a b, a ≠ b → Alternates (p a) (p b)) :
    ∃ shift : Fin n → Fin 3, shift ref = 0 ∧
      ∀ j, j ≠ ref → Precedes (shiftTriangle (p ref) (shift ref)) (shiftTriangle (p j) (shift j)) := by
  classical
  let shift (b : Fin n) := if different : ref ≠ b then (pairs ref b different).choose else 0
  have atRef : shift ref = 0 := by simp [shift]
  refine ⟨shift, atRef, fun j neq => ?_⟩
  rw [atRef]
  have others : shift j = (pairs ref j neq.symm).choose := by simp [shift, neq.symm]
  rw [others]
  have reference : shiftTriangle (p ref) 0 = p ref := by funext i; simp [shiftTriangle]
  rw [reference]
  exact precedes_of_phase _ _ _ (pairs ref j neq.symm).choose_spec

theorem sorted_precedence {α : Type*} (items : List α) (unique : items.Nodup)
    (before : α → α → Prop) (total : ∀ a b, a ≠ b → before a b ∨ before b a)
    (asymmetric : ∀ a b, before a b → before b a → False)
    (acyclic : ∀ a b c, before a b → before b c → before c a → False) :
    ∃ ordered : List α, ordered.Perm items ∧ ordered.Pairwise before := by
  classical
  have transitive : ∀ a b c, before a b → before b c → before a c := by
    intro a b c ab bc
    have ac : a ≠ c := by rintro rfl; exact asymmetric a b ab bc
    exact (total a c ac).resolve_right (acyclic a b c ab bc)
  let le (a b : α) : Bool := decide (a = b ∨ before a b)
  have decided_trans : ∀ a b c, le a b → le b c → le a c := by
    intro a b c ab bc
    simp only [le, decide_eq_true_eq] at ab bc ⊢
    rcases ab with rfl | ab
    · exact bc
    rcases bc with rfl | bc
    · exact Or.inr ab
    · exact Or.inr (transitive a b c ab bc)
  have decided_total : ∀ a b, le a b || le b a := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    by_cases equal : a = b
    · exact Or.inl (Or.inl equal)
    · rcases total a b equal with ab | ba
      · exact Or.inl (Or.inr ab)
      · exact Or.inr (Or.inr ba)
  let ordered := items.mergeSort le
  have permutation : ordered.Perm items := List.mergeSort_perm _ _
  refine ⟨ordered, permutation, ?_⟩
  exact ((List.pairwise_mergeSort decided_trans decided_total items).and
    (permutation.nodup_iff.mpr unique)).imp (fun both => by
      have compared : _ ∨ _ := of_decide_eq_true both.1
      exact compared.resolve_left both.2)

theorem exists_cyclic_numbering {n : Nat} [NeZero n] (p : Fin n → Triangle) (ref : Fin n)
    (pairs : ∀ a b, a ≠ b → Alternates (p a) (p b)) :
    ∃ (number : Fin n → Fin n) (shift : Fin n → Fin 3),
      Function.Bijective number ∧ number 0 = ref ∧ shift ref = 0 ∧
      ∀ i j, i < j → Precedes (shiftTriangle (p (number i)) (shift (number i)))
        (shiftTriangle (p (number j)) (shift (number j))) := by
  obtain ⟨shift, zeroShift, aligned⟩ := exists_aligned p ref pairs
  let q (b : Fin n) := shiftTriangle (p b) (shift b)
  let before (a b : Fin n) := Precedes (q a) (q b)
  have total (a b : Fin n) (different : a ≠ b) : before a b ∨ before b a := by
    by_cases ar : a = ref
    · subst a
      exact Or.inl (aligned b different.symm)
    by_cases br : b = ref
    · subst b
      exact Or.inr (aligned a different)
    exact precedes_total_of_alignment (q ref) (q a) (q b) (aligned a ar) (aligned b br)
      (alternates_shift (p a) (p b) (shift a) (shift b) (pairs a b different))
  obtain ⟨order, perm, sorted⟩ := sorted_precedence (List.finRange n) (List.nodup_finRange n)
    before total (fun a b => precedes_asymm (q a) (q b))
    (fun a b c => precedes_acyclic (q a) (q b) (q c))
  have len : order.length = n := by simpa using perm.length_eq
  let number (i : Fin n) : Fin n := order[i.val]'(by have := i.isLt; omega)
  have inj : Function.Injective number := by
    intro i j equal
    exact Fin.ext ((perm.nodup_iff.mpr (List.nodup_finRange n)).getElem_inj_iff.mp equal)
  have surj : Function.Surjective number := by
    intro b
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (perm.mem_iff.mpr (List.mem_finRange b))
    exact ⟨⟨i, by omega⟩, eq⟩
  have sequence (i j : Fin n) (lt : i < j) : before (number i) (number j) := by
    apply sorted.rel_get_of_lt
    exact lt
  obtain ⟨rank, found⟩ := surj ref
  have atZero : rank = 0 := by
    by_contra notZero
    have later : (0 : Fin n) < rank := Fin.pos_iff_ne_zero.mpr notZero
    have firstBefore := sequence 0 rank later
    rw [found] at firstBefore
    apply precedes_asymm (q (number 0)) (q ref) firstBefore
    exact aligned _ (fun equal => notZero (inj (found.trans equal.symm)))
  exact ⟨number, shift, ⟨inj, surj⟩, by simpa [atZero] using found, zeroShift, sequence⟩

end ES79.Alternating
