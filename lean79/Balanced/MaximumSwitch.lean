import Balanced.Cuts

/-! Neighboring unique maxima of a finite family of affine functions. -/
namespace ES79.Balanced

open ES8Geometry

def affineScore {α : Type*} (base slope : α → ℝ) (t : ℝ) (a : α) : ℝ :=
  base a + t * slope a

def IsStrictMaximum {α : Type*} (f : α → ℝ) (S : Finset α) (b : α) : Prop :=
  b ∈ S ∧ ∀ a ∈ S, a ≠ b → f a < f b

/-- Before a given winner, take the largest crossing time among the affine
functions which could meet its graph from above. -/
theorem preceding_maximum_switch {α : Type*} [DecidableEq α] (base slope : α → ℝ)
    {S : Finset α} {a b : α} {s t : ℝ} (st : s < t) (ab : a ≠ b)
    (atS : IsStrictMaximum (affineScore base slope s) S a)
    (atT : IsStrictMaximum (affineScore base slope t) S b) :
    ∃ r ∈ Set.Ioo s t, ∃ c ∈ S, slope c < slope b ∧
      affineScore base slope r c = affineScore base slope r b ∧
      ∀ x ∈ S, affineScore base slope r x ≤ affineScore base slope r b := by
  classical
  let crossing (x : α) := (base x - base b) / (slope b - slope x)
  let candidates := S.filter (fun x => slope x < slope b)
  have dx : slope a < slope b := by
    have gapS := atS.2 b atT.1 ab.symm
    have gapT := atT.2 a atS.1 ab
    unfold affineScore at gapS gapT
    by_contra! notPos
    have opposite := mul_nonneg (sub_nonneg.mpr st.le) (sub_nonneg.mpr notPos)
    linarith only [gapS,gapT,opposite]
  have aCand : a ∈ candidates := Finset.mem_filter.mpr ⟨atS.1,dx⟩
  have someCrossing : (candidates.image crossing).Nonempty := ⟨crossing a,
    Finset.mem_image_of_mem _ aCand⟩
  let r := (candidates.image crossing).max' someCrossing
  obtain ⟨c,hc,hcr⟩ := Finset.mem_image.mp (Finset.max'_mem _ someCrossing)
  have cw : ∀ x ∈ candidates, crossing x ≤ r := fun x hx =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)
  have gap {x : α} (hx : x ∈ candidates) (v : ℝ) :
      affineScore base slope v b - affineScore base slope v x =
        (v - crossing x) * (slope b - slope x) := by
    have nz : slope b - slope x ≠ 0 := ne_of_gt (sub_pos.mpr (Finset.mem_filter.mp hx).2)
    unfold affineScore crossing
    field_simp
    ring
  have sr : s < r := by
    apply lt_of_lt_of_le _ (cw a aCand)
    by_contra! le
    have nonnegative := mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr dx.le)
    have before := atS.2 b atT.1 ab.symm
    linarith only [before,nonnegative,gap aCand s]
  have hc' := Finset.mem_filter.mp hc
  have cb : c ≠ b := fun eq => (lt_irrefl _) (eq ▸ hc'.2)
  have rt : r < t := by
    by_contra! le
    have nonpositive := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
      (sub_nonneg.mpr hc'.2.le)
    have eq := gap hc t
    rw [hcr] at eq
    linarith only [nonpositive,eq,atT.2 c hc'.1 cb]
  refine ⟨r,⟨sr,rt⟩,c,hc'.1,hc'.2,?_,?_⟩
  · linarith only [gap hc r, show (r - crossing c) * (slope b - slope c) = 0 by rw [hcr,sub_self,zero_mul]]
  · intro x hx
    by_cases xb : x = b
    · simp [xb]
    by_cases less : slope x < slope b
    · have cand : x ∈ candidates := Finset.mem_filter.mpr ⟨hx,less⟩
      have nonnegative := mul_nonneg (sub_nonneg.mpr (cw x cand)) (sub_nonneg.mpr less.le)
      linarith only [gap cand r, nonnegative]
    · have prior := atT.2 x hx xb
      unfold affineScore at prior ⊢
      have mul := mul_nonneg (sub_nonneg.mpr rt.le) (sub_nonneg.mpr (le_of_not_gt less))
      linarith only [prior,mul]

theorem subsequent_maximum_switch {α : Type*} [DecidableEq α] (base slope : α → ℝ)
    {S : Finset α} {b c : α} {t u : ℝ} (tu : t < u) (bc : b ≠ c)
    (atT : IsStrictMaximum (affineScore base slope t) S b)
    (atU : IsStrictMaximum (affineScore base slope u) S c) :
    ∃ r ∈ Set.Ioo t u, ∃ a ∈ S, slope b < slope a ∧
      affineScore base slope r a = affineScore base slope r b ∧
      ∀ x ∈ S, affineScore base slope r x ≤ affineScore base slope r b := by
  let reverseSlope (a : α) := -slope a
  have reflect (q : ℝ) (a : α) : affineScore base reverseSlope (-q) a = affineScore base slope q a := by
    simp [affineScore,reverseSlope]
  have first : IsStrictMaximum (affineScore base reverseSlope (-u)) S c := by
    refine ⟨atU.1,fun a ha ac => ?_⟩
    simpa only [reflect] using atU.2 a ha ac
  have last : IsStrictMaximum (affineScore base reverseSlope (-t)) S b := by
    refine ⟨atT.1,fun a ha ab => ?_⟩
    simpa only [reflect] using atT.2 a ha ab
  obtain ⟨r,hr,a,ha,steeper,tie,below⟩ := preceding_maximum_switch base reverseSlope
    (neg_lt_neg tu) bc.symm first last
  have changeSign (i : α) : affineScore base reverseSlope r i = affineScore base slope (-r) i := by
    simpa only [neg_neg] using reflect (-r) i
  refine ⟨-r,⟨by linarith [hr.2],by linarith [hr.1]⟩,a,ha,?_,?_,?_⟩
  · exact neg_lt_neg_iff.mp steeper
  · simpa only [changeSign] using tie
  · intro x hx
    simpa only [changeSign] using below x hx

end ES79.Balanced
