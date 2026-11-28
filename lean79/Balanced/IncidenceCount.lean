import Balanced.Sweeps

/-! Double counting the strict 16/17 inclusions in the two sweeps. -/
namespace ES79.Balanced

open ES8Geometry Set

abbrev SmallSide := SizedSide 33 16
abbrev LargeSide := SizedSide 33 17
abbrev CutPair := SmallSide × LargeSide

private theorem nonempty_proper_of_card {S : Finset (Fin 33)} {k : ℕ}
    (card : S.card = k) (pos : 0 < k) (lt : k < 33) : S.Nonempty ∧ ∃ a, a ∉ S := by
  refine ⟨Finset.card_pos.mp (card.symm ▸ pos), ?_⟩
  by_contra h
  have all : S = Finset.univ := Finset.eq_univ_of_forall fun a =>
    Classical.byContradiction fun missing => h ⟨a,missing⟩
  simp [all] at card
  omega

private theorem width_nonzero {p : Fin 33 → Point} {S : Finset (Fin 33)}
    (card : S.card = 17) {u : Point} (atU : StrictSide p u S) : u ≠ (0,0) := by
  intro eq
  subst u
  obtain ⟨nonempty,outside⟩ := nonempty_proper_of_card card (by decide) (by decide)
  exact strictSide_zero_impossible nonempty outside atU

private def smallCompl (S : SmallSide) : LargeSide :=
  ⟨S.valᶜ, by simp [Finset.card_compl,S.property]⟩

private def largeCompl (S : LargeSide) : SmallSide :=
  ⟨S.valᶜ, by simp [Finset.card_compl,S.property]⟩

private theorem large_small_compl (S : LargeSide) : smallCompl (largeCompl S) = S :=
  Subtype.ext (compl_compl _)

private theorem small_large_compl (S : SmallSide) : largeCompl (smallCompl S) = S :=
  Subtype.ext (compl_compl _)

private def pairCompl (pair : CutPair) : CutPair := (largeCompl pair.2, smallCompl pair.1)

private theorem pairCompl_pairCompl (pair : CutPair) : pairCompl (pairCompl pair) = pair :=
  Prod.ext (small_large_compl _) (large_small_compl _)

noncomputable def largeSides (p : Fin 33 → Point) : Finset LargeSide := by
  classical
  exact Finset.univ.filter (fun s => ∃ u, StrictSide p u s.val)

noncomputable def cutPairs (p : Fin 33 → Point) : Finset CutPair := by
  classical
  exact Finset.univ.filter (fun s => ∃ u, StrictSide p u s.1.val ∧ StrictSide p u s.2.val)

theorem mem_largeSides {p : Fin 33 → Point} {s : LargeSide} :
    s ∈ largeSides p ↔ ∃ u, StrictSide p u s.val := by
  classical
  simp [largeSides]

theorem mem_cutPairs {p : Fin 33 → Point} {s : CutPair} :
    s ∈ cutPairs p ↔ ∃ u, StrictSide p u s.1.val ∧ StrictSide p u s.2.val := by
  classical
  simp [cutPairs]

private def familyAt (p : Fin 33 → Point) {σ : Type*} (encode : σ → Finset (Finset (Fin 33)))
    (s : σ) (u : Point) : Prop := ∀ S ∈ encode s, StrictSide p u S

open Classical in
private theorem count_sweep_union {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : Fin 33 → Point) (encode : σ → Finset (Finset (Fin 33)))
    (hasLarge : ∀ s, ∃ S ∈ encode s, S.card = 17)
    (uniqueHorizontal : ∀ x : ℝ, x ≠ 0 → ∃! s, familyAt p encode s (x,0))
    (differentHorizontal : ∀ s, ¬ (familyAt p encode s (1,0) ∧ familyAt p encode s (-1,0))) :
    let all := Finset.univ.filter (fun s => ∃ u, familyAt p encode s u)
    let upper := Finset.univ.filter (fun s => ∃ t : ℝ, familyAt p encode s (t,1))
    let lower := Finset.univ.filter (fun s => ∃ t : ℝ, familyAt p encode s (t,-1))
    all.card + 2 = upper.card + lower.card := by
  classical
  dsimp only
  obtain ⟨right,rightAt,rightUnique⟩ := uniqueHorizontal 1 one_ne_zero
  obtain ⟨left,leftAt,leftUnique⟩ := uniqueHorizontal (-1) (neg_ne_zero.mpr one_ne_zero)
  have lr : left ≠ right := fun eq => differentHorizontal right ⟨rightAt,eq ▸ leftAt⟩
  let all := Finset.univ.filter (fun s => ∃ u, familyAt p encode s u)
  let upper := Finset.univ.filter (fun s => ∃ t : ℝ, familyAt p encode s (t,1))
  let lower := Finset.univ.filter (fun s => ∃ t : ℝ, familyAt p encode s (t,-1))
  change all.card + 2 = upper.card + lower.card
  have every : upper ∪ lower = all := by
    ext s
    simp only [upper,lower,all,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro (⟨t,atT⟩ | ⟨t,atT⟩) <;> exact ⟨_,atT⟩
    · rintro ⟨⟨x,y⟩,atU⟩
      rcases lt_trichotomy y 0 with neg | rfl | pos
      · right
        refine ⟨(-y)⁻¹ * x,fun S hS => ?_⟩
        have mul := strictSide_pos_smul (atU S hS) (inv_pos.mpr (neg_pos.mpr neg))
        have norm : (-y)⁻¹ * y = -1 := by
          rw [inv_neg,neg_mul,inv_mul_cancel₀ (ne_of_lt neg)]
        simpa only [Prod.smul_mk,smul_eq_mul,norm] using mul
      · obtain ⟨t,both⟩ := horizontal_sides_in_sweeps p (encode s) atU
        exact Or.inl ⟨t,fun S hS => (both S hS).1⟩
      · left
        refine ⟨y⁻¹ * x,fun S hS => ?_⟩
        have mul := strictSide_pos_smul (atU S hS) (inv_pos.mpr pos)
        simpa only [Prod.smul_mk,smul_eq_mul,inv_mul_cancel₀ (ne_of_gt pos)] using mul
  have together : upper ∩ lower = {left,right} := by
    ext s
    simp only [upper,lower,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨t,atT⟩,⟨v,atV⟩⟩
      have horizontal := direction_of_sides_in_both_sweeps (encode s) atT atV
      obtain ⟨S,hS,card⟩ := hasLarge s
      have nonzero : t+v ≠ 0 := fun eq => width_nonzero card (horizontal S hS) (by simp [eq])
      rcases lt_or_gt_of_ne nonzero with neg | pos
      · left
        apply leftUnique
        intro T hT
        have mul := strictSide_pos_smul (horizontal T hT) (inv_pos.mpr (neg_pos.mpr neg))
        have norm : (-(t+v))⁻¹ * (t+v) = -1 := by
          rw [inv_neg,neg_mul,inv_mul_cancel₀ nonzero]
        simpa only [Prod.smul_mk,smul_eq_mul,norm,mul_zero] using mul
      · right
        apply rightUnique
        intro T hT
        have mul := strictSide_pos_smul (horizontal T hT) (inv_pos.mpr pos)
        simpa only [Prod.smul_mk,smul_eq_mul,inv_mul_cancel₀ nonzero,mul_zero] using mul
    · rintro (eq | eq)
      · rw [eq]
        obtain ⟨t,both⟩ := horizontal_sides_in_sweeps p (encode left) leftAt
        exact ⟨⟨t,fun S hS => (both S hS).1⟩,⟨t,fun S hS => (both S hS).2⟩⟩
      · rw [eq]
        obtain ⟨t,both⟩ := horizontal_sides_in_sweeps p (encode right) rightAt
        exact ⟨⟨t,fun S hS => (both S hS).1⟩,⟨t,fun S hS => (both S hS).2⟩⟩
  have count := Finset.card_union_add_card_inter upper lower
  simpa [every,together,lr] using count

private theorem exists_horizontal {p : Fin 33 → Point} {k : ℕ}
    (xInj : Function.Injective (fun i => (p i).1)) (pos : 0 < k) (bound : k < 33)
    {x : ℝ} (nonzero : x ≠ 0) : ∃! S : SizedSide 33 k, StrictSide p (x,0) S.val := by
  obtain ⟨e,sorted⟩ := sorted_scores (fun i => projection (x,0) (p i))
  have scoresInj : Function.Injective (fun i => projection (x,0) (p i)) := by
    intro a b same
    apply xInj
    simp only [projection,zero_mul,add_zero] at same
    exact mul_left_cancel₀ nonzero same
  have gap : projection (x,0) (p (e ⟨k-1,by omega⟩)) < projection (x,0) (p (e ⟨k,bound⟩)) := by
    apply lt_of_le_of_ne (sorted (show (⟨k-1,by omega⟩ : Fin 33) ≤ ⟨k,bound⟩ from by
      change k-1 ≤ k
      omega))
    intro eq
    have same := congrArg Fin.val (e.injective (scoresInj eq))
    change k-1 = k at same
    omega
  obtain ⟨s,sSide⟩ := exists_strictSide_of_rank_gap pos bound e sorted gap
  exact ⟨s,sSide,fun t tSide => Subtype.ext (strictSide_unique
    (t.property.trans s.property.symm) tSide sSide)⟩

private theorem horizontal_opposites {p : Fin 33 → Point} {s : LargeSide}
    (right : StrictSide p (1,0) s.val) (left : StrictSide p (-1,0) s.val) : False := by
  exact width_nonzero s.property (strictSide_add right left) (by norm_num)

private theorem card_filter_via_equiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (predicate : σ → Prop) [DecidablePred predicate] {k : ℕ}
    (count : Subtype predicate ≃ Fin k) : (Finset.univ.filter predicate).card = k := by
  simpa [Fintype.card_subtype] using Fintype.card_congr count

theorem card_largeSides {p : Fin 33 → Point}
    (xInj : Function.Injective (fun i => (p i).1)) :
    (largeSides p).card = (failedSlopes p 16).card + (failedSlopes p 17).card := by
  classical
  let encode (s : LargeSide) := ({s.val} : Finset (Finset (Fin 33)))
  have family (s : LargeSide) (u : Point) : familyAt p encode s u ↔ StrictSide p u s.val := by
    simp [familyAt,encode]
  have count := count_sweep_union p encode (fun s => ⟨s.val,by simp [encode],s.property⟩)
    (fun x nonzero => by
      simpa only [family] using (exists_horizontal xInj (k := 17) (by decide) (by decide) nonzero))
    (fun s ⟨right,left⟩ => horizontal_opposites ((family _ _).mp right) ((family _ _).mp left))
  simp only [family] at count
  have upper := card_filter_via_equiv (fun s : LargeSide => ∃ t : ℝ, StrictSide p (t,1) s.val)
    (sweepSidesEquiv xInj (k := 17) (by decide) (by decide))
  let flip : {s : LargeSide // ∃ t : ℝ, StrictSide p (t,-1) s.val} ≃
      {s : SmallSide // ∃ t : ℝ, StrictSide p (t,1) s.val} :=
    { toFun := fun s => ⟨largeCompl s.val,by
        obtain ⟨t,atT⟩ := s.property
        exact ⟨-t,by simpa [largeCompl] using strictSide_compl atT⟩⟩
      invFun := fun s => ⟨smallCompl s.val,by
        obtain ⟨t,atT⟩ := s.property
        exact ⟨-t,by simpa [smallCompl] using strictSide_compl atT⟩⟩
      left_inv := fun s => Subtype.ext (large_small_compl s.val)
      right_inv := fun s => Subtype.ext (small_large_compl s.val) }
  have lower := card_filter_via_equiv (fun s : LargeSide => ∃ t : ℝ, StrictSide p (t,-1) s.val)
    (flip.trans (sweepSidesEquiv xInj (k := 16) (by decide) (by decide)))
  rw [upper,lower] at count
  change (largeSides p).card + 2 = _ at count
  omega

theorem card_cutPairs {p : Fin 33 → Point}
    (xInj : Function.Injective (fun i => (p i).1))
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0) :
    (cutPairs p).card = 2 * (largeSides p).card := by
  classical
  let encode (s : CutPair) := ({s.1.val,s.2.val} : Finset (Finset (Fin 33)))
  have family (s : CutPair) (u : Point) : familyAt p encode s u ↔
      StrictSide p u s.1.val ∧ StrictSide p u s.2.val := by
    simp [familyAt,encode]
  have count := count_sweep_union p encode (fun s => ⟨s.2.val,by simp [encode],s.2.property⟩)
    (fun x nonzero => by
      obtain ⟨small,sAt,sUnique⟩ := exists_horizontal xInj (k := 16) (by decide) (by decide) nonzero
      obtain ⟨large,lAt,lUnique⟩ := exists_horizontal xInj (k := 17) (by decide) (by decide) nonzero
      refine ⟨(small,large),(family _ _).mpr ⟨sAt,lAt⟩,fun t atT => ?_⟩
      exact Prod.ext (sUnique t.1 ((family _ _).mp atT).1) (lUnique t.2 ((family _ _).mp atT).2))
    (fun s ⟨right,left⟩ => horizontal_opposites ((family _ _).mp right).2 ((family _ _).mp left).2)
  simp only [family] at count
  let eqUpper := sweepPairsEquiv xInj (k := 16) (by decide) (by decide)
  have upper := card_filter_via_equiv
    (fun s : CutPair => ∃ t : ℝ, StrictSide p (t,1) s.1.val ∧ StrictSide p (t,1) s.2.val) eqUpper
  let flip : {s : CutPair // ∃ t : ℝ, StrictSide p (t,-1) s.1.val ∧ StrictSide p (t,-1) s.2.val} ≃
      {s : CutPair // ∃ t : ℝ, StrictSide p (t,1) s.1.val ∧ StrictSide p (t,1) s.2.val} :=
    { toFun := fun s => ⟨pairCompl s.val,by
        obtain ⟨t,sAt,lAt⟩ := s.property
        exact ⟨-t,by simpa [pairCompl,largeCompl] using strictSide_compl lAt,
          by simpa [pairCompl,smallCompl] using strictSide_compl sAt⟩⟩
      invFun := fun s => ⟨pairCompl s.val,by
        obtain ⟨t,sAt,lAt⟩ := s.property
        exact ⟨-t,by simpa [pairCompl,largeCompl] using strictSide_compl lAt,
          by simpa [pairCompl,smallCompl] using strictSide_compl sAt⟩⟩
      left_inv := fun s => Subtype.ext (pairCompl_pairCompl s.val)
      right_inv := fun s => Subtype.ext (pairCompl_pairCompl s.val) }
  have lower := card_filter_via_equiv
    (fun s : CutPair => ∃ t : ℝ, StrictSide p (t,-1) s.1.val ∧ StrictSide p (t,-1) s.2.val)
    (flip.trans eqUpper)
  rw [upper,lower,Finset.card_union_of_disjoint (failedSlopes_disjoint xInj (k := 16)
    (by decide) (by decide) general)] at count
  change (cutPairs p).card + 2 = ((failedSlopes p 16).card + (failedSlopes p 17).card + 1) +
    ((failedSlopes p 16).card + (failedSlopes p 17).card + 1) at count
  rw [card_largeSides xInj]
  omega

attribute [irreducible] largeSides cutPairs

end ES79.Balanced
