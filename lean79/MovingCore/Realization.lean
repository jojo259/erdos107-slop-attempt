import MovingCore.Geometry

/-! Verify the exact coordinate realization by pruning a search at each odd quadruple. -/
namespace ES79.MovingCore

open ES8Geometry ES79.Alternating

def IntegerDistinct (n : Nat) (coords : Array (ℤ × ℤ)) : Prop :=
  ∀ i j : Fin n, integerPoint coords i = integerPoint coords j → i = j

instance (n : Nat) (coords : Array (ℤ × ℤ)) : Decidable (IntegerDistinct n coords) := by
  unfold IntegerDistinct
  infer_instance

theorem real_injective {n : Nat} {coords : Array (ℤ × ℤ)} (distinct : IntegerDistinct n coords) :
    Set.InjOn (realPoint coords) {i | i < n} := by
  intro i hi j hj same
  have sameFst := congrArg Prod.fst same
  have sameSnd := congrArg Prod.snd same
  change ((integerPoint coords i).1 : ℝ) = ((integerPoint coords j).1 : ℝ) at sameFst
  change ((integerPoint coords i).2 : ℝ) = ((integerPoint coords j).2 : ℝ) at sameSnd
  have equal : integerPoint coords i = integerPoint coords j := by
    apply Prod.ext
    · exact_mod_cast sameFst
    · exact_mod_cast sameSnd
  exact congrArg Fin.val (distinct ⟨i,hi⟩ ⟨j,hj⟩ equal)

def IntegerGeneral (n : Nat) (coords : Array (ℤ × ℤ)) : Prop :=
  ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → intTurn coords i j k ≠ 0

instance (n : Nat) (coords : Array (ℤ × ℤ)) : Decidable (IntegerGeneral n coords) := by
  unfold IntegerGeneral
  infer_instance

theorem real_general {n : Nat} {coords : Array (ℤ × ℤ)} (general : IntegerGeneral n coords) :
    LabelGeneral n (realPoint coords) := by
  intro a b c an bn cn ab ac bc
  rw [real_turn]
  exact_mod_cast general ⟨a,an⟩ ⟨b,bn⟩ ⟨c,cn⟩ (ne_of_apply_ne Fin.val ab)
    (ne_of_apply_ne Fin.val ac) (ne_of_apply_ne Fin.val bc)

def IntSignsAgree (n : Nat) (left right : Array (ℤ × ℤ)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → (intTurn left i j k < 0 ↔ intTurn right i j k < 0)

instance (n : Nat) (left right : Array (ℤ × ℤ)) : Decidable (IntSignsAgree n left right) := by
  unfold IntSignsAgree
  infer_instance

theorem same_real_signs {n : Nat} {left right : Array (ℤ × ℤ)} (same : IntSignsAgree n left right) :
    SameOldSigns n left (realPoint right) := by
  intro a b c ab bc cn
  rw [real_turn]
  exact_mod_cast (same ⟨a,ab.trans (bc.trans cn)⟩ ⟨b,bc.trans cn⟩ ⟨c,cn⟩ ab bc).symm

private def intQuad (coords : Array (ℤ × ℤ)) (a b c d : Nat) : ℤ :=
  intTurn coords a b c * intTurn coords a b d * intTurn coords a c d * intTurn coords b c d

private def mayAppend (coords : Array (ℤ × ℤ)) (chosen : List Nat) (d : Nat) : Bool :=
  (choices 3 chosen).all fun
    | [a,b,c] => 0 < intQuad coords a b c d
    | _ => false

private def search (allowed : List Nat → Nat → Bool) : List Nat → List Nat → Nat → Bool
  | _, _, 0 => true
  | [], _, _+1 => false
  | i::pool, chosen, k+1 =>
    (allowed chosen i && search allowed pool (chosen ++ [i]) k) || search allowed pool chosen (k+1)

private theorem search_complete {allowed : List Nat → Nat → Bool} {pool word chosen : List Nat}
    (sub : word.Sublist pool)
    (valid : ∀ lead i rest, word = lead ++ i :: rest → allowed (chosen ++ lead) i = true) :
    search allowed pool chosen word.length = true := by
  induction pool generalizing word chosen with
  | nil => simp [List.sublist_nil.mp sub,search]
  | cons i pool ih =>
    rcases List.sublist_cons_iff.mp sub with skip | ⟨rest,rfl,follow⟩
    · cases word with
      | nil => rfl
      | cons j word =>
        rw [List.length_cons, search, Bool.or_eq_true]
        exact Or.inr (ih skip valid)
    · rw [List.length_cons,search,Bool.or_eq_true]
      apply Or.inl
      rw [Bool.and_eq_true]
      refine ⟨by simpa using valid [] i rest rfl,ih follow ?_⟩
      intro lead j tail eq
      rw [List.append_assoc]
      exact valid (i::lead) j tail (by simp [eq])

def searchSeven (coords : Array (ℤ × ℤ)) (n : Nat) : Bool :=
  search (mayAppend coords) (List.range n) [] 7

theorem no_heptagon_of_search {n : Nat} {coords : Array (ℤ × ℤ)}
    (inj : IntegerDistinct n coords) (gp : IntegerGeneral n coords) (test : searchSeven coords n = false) :
    ¬ ES7Geometry.HasConvexHeptagon (realPoint coords '' {i | i < n}) := by
  classical
  let p := realPoint coords
  rintro ⟨S,seven,inside,convex⟩
  let indices := (Finset.range n).filter fun i => p i ∈ S
  have replay : indices.image p = S := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,hi,rfl⟩ := inside hx
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hx⟩,rfl⟩
  have indexCard : indices.card = 7 := by
    rw [← seven,← replay,Finset.card_image_of_injOn]
    intro i hi j hj
    exact real_injective inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  let word := indices.sort (· ≤ ·)
  have sorted : word.SortedLT := Finset.sortedLT_sort _
  have size : word.length = 7 := by simpa [word] using indexCard
  have member {i : Nat} (hi : i ∈ word) : i < n ∧ p i ∈ S := by
    simpa [word,indices] using (Finset.mem_sort (· ≤ ·)).mp hi
  have sub := (mem_choices.mp (choices_of_sorted_subset (List.sortedLT_range n) sorted
    (fun _ hi => List.mem_range.mpr (member hi).1) size)).1
  have valid : ∀ lead d rest, word = lead ++ d :: rest → mayAppend coords ([] ++ lead) d = true := by
    intro lead d rest eq
    rw [mayAppend,List.all_eq_true]
    intro triple taken
    obtain ⟨sub3,len⟩ := mem_choices.mp taken
    obtain ⟨a,b,c,rfl⟩ : ∃ a b c, triple = [a,b,c] := by
      rcases triple with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;> simp at len
      exact ⟨a,b,c,by simp [len]⟩
    have sub4 : ([a,b,c,d] : List Nat).Sublist word := by
      rw [eq]
      exact sub3.append ((List.nil_sublist rest).cons_cons d)
    have pair := sorted.pairwise.sublist sub4
    have ab := (List.pairwise_cons.mp pair).1 b (by simp)
    have bc := (List.pairwise_cons.mp (List.pairwise_cons.mp pair).2).1 c (by simp)
    have cd := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp pair).2).2).1 d (by simp)
    have ac := ab.trans bc
    have bd := bc.trans cd
    have ad := ab.trans bd
    have ⟨an,ha⟩ := member (sub4.subset (by simp : a ∈ [a,b,c,d]))
    have ⟨bn,hb⟩ := member (sub4.subset (by simp : b ∈ [a,b,c,d]))
    have ⟨cn,hc⟩ := member (sub4.subset (by simp : c ∈ [a,b,c,d]))
    have ⟨dn,hd⟩ := member (sub4.subset (by simp : d ∈ [a,b,c,d]))
    have distinct {i j : Nat} (in' : i < n) (jn : j < n) (lt : i < j) : p i ≠ p j :=
      fun eq => lt.ne (real_injective inj in' jn eq)
    have nz := mul_ne_zero (mul_ne_zero (mul_ne_zero
      (real_general gp a b c an bn cn ab.ne ac.ne bc.ne)
      (real_general gp a b d an bn dn ab.ne ad.ne bd.ne))
      (real_general gp a c d an cn dn ac.ne ad.ne cd.ne))
      (real_general gp b c d bn cn dn bc.ne bd.ne cd.ne)
    have positive : 0 < quadProduct (p a) (p b) (p c) (p d) := by
      rcases lt_or_gt_of_ne nz with negative | positive
      · exact False.elim (not_convex_position_of_negative_quad (↑S : Set Point) ha hb hc hd
          (distinct an bn ab) (distinct an cn ac) (distinct an dn ad) (distinct bn cn bc)
          (distinct bn dn bd) (distinct cn dn cd) negative convex)
      · exact positive
    change decide (0 < intQuad coords a b c d) = true
    apply decide_eq_true
    unfold p quadProduct at positive
    exact_mod_cast (show (0 : ℝ) < (intQuad coords a b c d : ℝ) from by
      simpa only [intQuad, Int.cast_mul, ← real_turn] using positive)
  have existsInSearch := search_complete sub valid
  rw [size,← searchSeven] at existsInSearch
  rw [existsInSearch] at test
  contradiction

end ES79.MovingCore
