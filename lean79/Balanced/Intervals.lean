import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Counting the distinct states in a sweep along the real line. -/
namespace ES79.Balanced

open Set

theorem exists_strict_threshold (below above : Finset ℝ)
    (apart : ∀ x ∈ below, ∀ y ∈ above, x < y) :
    ∃ t : ℝ, (∀ x ∈ below, x < t) ∧ (∀ y ∈ above, t < y) := by
  by_cases hasBelow : below.Nonempty
  · by_cases hasAbove : above.Nonempty
    · let lo := below.max' hasBelow
      let hi := above.min' hasAbove
      have strict : lo < hi := apart _ (below.max'_mem _) _ (above.min'_mem _)
      refine ⟨(lo+hi)/2, ?_, ?_⟩
      · intro x hx
        have bound : x ≤ lo := below.le_max' x hx
        linarith
      · intro y hy
        have bound : hi ≤ y := above.min'_le y hy
        linarith
    · refine ⟨below.max' hasBelow + 1, ?_, fun y hy => False.elim (hasAbove ⟨y,hy⟩)⟩
      intro x hx
      linarith [below.le_max' x hx]
  · by_cases hasAbove : above.Nonempty
    · refine ⟨above.min' hasAbove - 1, (fun x hx => False.elim (hasBelow ⟨x,hx⟩)), ?_⟩
      intro y hy
      linarith [above.min'_le y hy]
    · exact ⟨0,fun x hx => False.elim (hasBelow ⟨x,hx⟩),
        fun y hy => False.elim (hasAbove ⟨y,hy⟩)⟩

noncomputable def intervalRank (bad : Finset ℝ) (t : ℝ) : Nat :=
  (bad.filter (· < t)).card

theorem intervalRank_le (bad : Finset ℝ) (t : ℝ) : intervalRank bad t ≤ bad.card :=
  Finset.card_filter_le _ _

theorem exists_intervalRank (bad : Finset ℝ) {k : Nat} (bound : k ≤ bad.card) :
    ∃ t, t ∉ bad ∧ intervalRank bad t = k := by
  classical
  let ordered := bad.sort
  let left := (ordered.take k).toFinset
  let right := (ordered.drop k).toFinset
  have combined : ordered.take k ++ ordered.drop k = ordered := List.take_append_drop _ _
  have splitting (x : ℝ) : x ∈ bad ↔ x ∈ left ∨ x ∈ right := by
    change x ∈ bad ↔ x ∈ (ordered.take k).toFinset ∨ x ∈ (ordered.drop k).toFinset
    rw [List.mem_toFinset,List.mem_toFinset,← List.mem_append,combined]
    exact (Finset.mem_sort _).symm
  have allIncreasing : (ordered.take k ++ ordered.drop k).Pairwise (· < ·) := by
    rw [combined]
    exact bad.sortedLT_sort.pairwise
  have apart : ∀ x ∈ left, ∀ y ∈ right, x < y := by
    intro x hx y hy
    exact (List.pairwise_append.mp allIncreasing).2.2 x (List.mem_toFinset.mp hx)
      y (List.mem_toFinset.mp hy)
  obtain ⟨t,lower,upper⟩ := exists_strict_threshold left right apart
  refine ⟨t, ?_, ?_⟩
  · intro badAt
    rcases (splitting t).mp badAt with leftAt | rightAt
    · exact (lt_irrefl t) (lower t leftAt)
    · exact (lt_irrefl t) (upper t rightAt)
  have before : bad.filter (· < t) = left := by
    ext x
    constructor
    · intro hx
      rcases (splitting x).mp (Finset.mem_filter.mp hx).1 with yes | no
      · exact yes
      · exact False.elim ((not_lt_of_ge (upper x no).le) (Finset.mem_filter.mp hx).2)
    · intro hx
      exact Finset.mem_filter.mpr ⟨(splitting x).mpr (Or.inl hx),lower x hx⟩
  rw [intervalRank,before]
  change (ordered.take k).toFinset.card = k
  rw [List.toFinset_card_of_nodup bad.sortedLT_sort.nodup.take, List.length_take]
  simp [Nat.min_eq_left bound]

private theorem intervalRank_same_of_clear {bad : Finset ℝ} {x y : ℝ} (xy : x ≤ y)
    (clear : ∀ t ∈ Icc x y, t ∉ bad) : intervalRank bad x = intervalRank bad y := by
  unfold intervalRank
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨mem,lt⟩
    exact ⟨mem,lt.trans_le xy⟩
  · rintro ⟨mem,lt⟩
    exact ⟨mem,lt_of_not_ge fun ge => clear t ⟨ge,lt.le⟩ mem⟩

private theorem clear_of_intervalRank_same {bad : Finset ℝ} {x y : ℝ}
    (xy : x ≤ y) (hx : x ∉ bad) (hy : y ∉ bad)
    (same : intervalRank bad x = intervalRank bad y) : ∀ t ∈ Icc x y, t ∉ bad := by
  have sub : bad.filter (· < x) ⊆ bad.filter (· < y) := by
    intro z hz
    obtain ⟨member,lt⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨member,lt.trans_le xy⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa only [intervalRank] using same.ge)
  intro t ht member
  have left : x < t := lt_of_le_of_ne ht.1 (fun same => hx (same.symm ▸ member))
  have right : t < y := lt_of_le_of_ne ht.2 (fun same => hy (same ▸ member))
  have before : t ∈ bad.filter (· < x) := eq.symm ▸ Finset.mem_filter.mpr ⟨member,right⟩
  exact (not_lt_of_ge left.le) (Finset.mem_filter.mp before).2

private theorem state_constant_of_clear {σ : Type*} (domain : σ → Set ℝ) (bad : Finset ℝ)
    (openDomain : ∀ s, IsOpen (domain s))
    (cover : ∀ t, t ∉ bad ↔ ∃ s, t ∈ domain s)
    (distinct : ∀ {s t} {x}, x ∈ domain s → x ∈ domain t → s = t)
    {s t : σ} {x y : ℝ} (xy : x ≤ y) (atX : x ∈ domain s) (atY : y ∈ domain t)
    (clear : ∀ z ∈ Icc x y, z ∉ bad) : s = t := by
  classical
  by_contra different
  let other : Set ℝ := ⋃ t : {v : σ // v ≠ s}, domain t
  have openOther : IsOpen other := isOpen_iUnion (fun v => openDomain v.val)
  have covering : Icc x y ⊆ domain s ∪ other := by
    intro z hz
    obtain ⟨v,hv⟩ := (cover z).mp (clear z hz)
    by_cases same : v = s
    · exact Or.inl (same ▸ hv)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨v,same⟩,hv⟩)
  obtain ⟨z, _, ha, hb⟩ := isPreconnected_Icc (domain s) other
    (openDomain _) openOther covering
    ⟨x,⟨le_rfl,xy⟩,atX⟩ ⟨y,⟨xy,le_rfl⟩,mem_iUnion.mpr ⟨⟨t,Ne.symm different⟩,atY⟩⟩
  obtain ⟨v,hv⟩ := mem_iUnion.mp hb
  exact v.property (distinct hv ha)

/-- Open interval domains that cover all but finitely many real parameters
have one active state per interval between the omitted parameters. -/
noncomputable def intervalStatesEquiv {σ : Type*} (domain : σ → Set ℝ) (bad : Finset ℝ)
    (openDomain : ∀ s, IsOpen (domain s)) (connected : ∀ s, (domain s).OrdConnected)
    (cover : ∀ t, t ∉ bad ↔ ∃ s, t ∈ domain s)
    (distinct : ∀ {s t} {x}, x ∈ domain s → x ∈ domain t → s = t) :
    {s : σ // (domain s).Nonempty} ≃ Fin (bad.card + 1) := by
  classical
  let time (s : {s : σ // (domain s).Nonempty}) := s.property.choose
  have chosen (s : {s : σ // (domain s).Nonempty}) : time s ∈ domain s.val :=
    s.property.choose_spec
  let rank (s : {s : σ // (domain s).Nonempty}) : Fin (bad.card + 1) :=
    ⟨intervalRank bad (time s), Nat.lt_succ_of_le (intervalRank_le _ _)⟩
  have no_bad {s : σ} {t : ℝ} (ht : t ∈ domain s) : t ∉ bad :=
    (cover t).mpr ⟨s,ht⟩
  have same_state {s t : σ} {x y : ℝ} (xy : x ≤ y) (hx : x ∈ domain s) (hy : y ∈ domain t)
      (eq : intervalRank bad x = intervalRank bad y) : s = t :=
    state_constant_of_clear domain bad openDomain cover distinct xy hx hy
      (clear_of_intervalRank_same xy (no_bad hx) (no_bad hy) eq)
  have same_rank {s : σ} {x y : ℝ} (xy : x ≤ y) (hx : x ∈ domain s) (hy : y ∈ domain s) :
      intervalRank bad x = intervalRank bad y := by
    apply intervalRank_same_of_clear xy
    intro z hz
    exact no_bad ((connected s).out hx hy hz)
  refine Equiv.ofBijective rank ⟨?_,?_⟩
  · intro a b equal
    apply Subtype.ext
    have same := congrArg Fin.val equal
    rcases le_total (time a) (time b) with le | le
    · exact same_state le (chosen a) (chosen b) same
    · exact (same_state le (chosen b) (chosen a) same.symm).symm
  · intro i
    obtain ⟨t,clear,position⟩ := exists_intervalRank bad (Nat.le_of_lt_succ i.isLt)
    obtain ⟨s,live⟩ := (cover t).mp clear
    let active : {s : σ // (domain s).Nonempty} := ⟨s,⟨t,live⟩⟩
    refine ⟨active,Fin.ext ?_⟩
    change intervalRank bad (time active) = i.val
    rcases le_total (time active) t with le | le
    · exact (same_rank le (chosen active) live).trans position
    · exact (same_rank le live (chosen active)).symm.trans position

end ES79.Balanced
