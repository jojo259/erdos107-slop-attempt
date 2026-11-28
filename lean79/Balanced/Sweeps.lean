import Balanced.Cuts
import Mathlib.Order.Interval.Finset.Fin

/-! Sweep the linear score `t * x + y`. A failed cut is a tie at the boundary rank. -/
namespace ES79.Balanced

open ES8Geometry Set

abbrev SizedSide (n k : Nat) := {S : Finset (Fin n) // S.card = k}

def sweepScore (p : Point) (t : ℝ) : ℝ := projection (t,1) p

theorem sorted_scores {n : Nat} (score : Fin n → ℝ) :
    ∃ e : Fin n ≃ Fin n, Monotone (score ∘ e) := by
  classical
  let rel (a b : Fin n) := decide (score a ≤ score b)
  let items := List.finRange n
  let ordered := items.mergeSort rel
  have tr (a b c : Fin n) : rel a b → rel b c → rel a c := by
    simpa [rel] using (le_trans : score a ≤ score b → score b ≤ score c → score a ≤ score c)
  have total (a b : Fin n) : rel a b || rel b a := by
    simpa [rel] using le_total (score a) (score b)
  have sorted : ordered.Pairwise (fun a b => score a ≤ score b) := by
    simpa [ordered,rel] using List.pairwise_mergeSort tr total items
  have perm : ordered.Perm items := List.mergeSort_perm _ _
  have len : ordered.length = n := by simpa [items] using perm.length_eq
  let rank (i : Fin n) := ordered[i.val]'(by have := i.isLt; omega)
  have inj : Function.Injective rank := fun i j eq =>
    Fin.ext ((perm.nodup_iff.mpr (List.nodup_finRange n)).getElem_inj_iff.mp eq)
  have surj : Function.Surjective rank := by
    intro b
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem (perm.mem_iff.mpr (List.mem_finRange b))
    exact ⟨⟨i,by omega⟩,eq⟩
  let e := Equiv.ofBijective rank ⟨inj,surj⟩
  refine ⟨e, ?_⟩
  intro i j le
  rcases lt_or_eq_of_le le with lt | rfl
  · exact sorted.rel_get_of_lt lt
  · rfl

theorem exists_strictSide_of_rank_gap {n k : Nat} {p : Fin n → Point} {u : Point}
    (pos : 0 < k) (bound : k < n) (e : Fin n ≃ Fin n)
    (sorted : Monotone (fun i => projection u (p (e i))))
    (gap : projection u (p (e ⟨k-1,by omega⟩)) < projection u (p (e ⟨k,bound⟩))) :
    ∃ S : SizedSide n k, StrictSide p u S.val := by
  classical
  let endIndex : Fin n := ⟨k,bound⟩
  let side := (Finset.Iio endIndex).image e
  have card : side.card = k := by
    rw [Finset.card_image_of_injective _ e.injective]
    exact Fin.card_Iio _
  refine ⟨⟨side,card⟩, ?_⟩
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,rfl⟩ := e.surjective b
  have iBefore : i < endIndex := Finset.mem_Iio.mp hi
  have jAfter : endIndex ≤ j := le_of_not_gt (fun lt =>
    hb (Finset.mem_image_of_mem _ (Finset.mem_Iio.mpr lt)))
  exact lt_of_le_of_lt (sorted (show i ≤ (⟨k-1,by omega⟩ : Fin n) from by
    change i.val ≤ k-1
    have : i.val < k := iBefore
    omega)) (lt_of_lt_of_le gap (sorted jAfter))

theorem rank_tie_of_no_side {n k : Nat} {p : Fin n → Point} {u : Point}
    (pos : 0 < k) (bound : k < n) (e : Fin n ≃ Fin n)
    (sorted : Monotone (fun i => projection u (p (e i))))
    (bad : ¬ ∃ S : SizedSide n k, StrictSide p u S.val) :
    projection u (p (e ⟨k-1,by omega⟩)) = projection u (p (e ⟨k,bound⟩)) := by
  apply le_antisymm (sorted (show (⟨k-1,by omega⟩ : Fin n) ≤ ⟨k,bound⟩ from by
    change k - 1 ≤ k
    omega))
  exact le_of_not_gt (fun gap => bad (exists_strictSide_of_rank_gap pos bound e sorted gap))

noncomputable def tieSlopes {n : Nat} (p : Fin n → Point) : Finset ℝ := by
  classical
  exact Finset.univ.image fun ij : Fin n × Fin n =>
    ((p ij.2).2 - (p ij.1).2) / ((p ij.1).1 - (p ij.2).1)

noncomputable def failedSlopes {n : Nat} (p : Fin n → Point) (k : Nat) : Finset ℝ := by
  classical
  exact (tieSlopes p).filter (fun t => ¬ ∃ S : SizedSide n k, StrictSide p (t,1) S.val)

theorem mem_failedSlopes {n k : Nat} {p : Fin n → Point}
    (xInj : Function.Injective (fun i => (p i).1)) (pos : 0 < k) (bound : k < n) (t : ℝ) :
    t ∈ failedSlopes p k ↔ ¬ ∃ S : SizedSide n k, StrictSide p (t,1) S.val := by
  classical
  unfold failedSlopes
  rw [Finset.mem_filter]
  refine ⟨And.right, fun bad => ⟨?_,bad⟩⟩
  obtain ⟨e,sorted⟩ := sorted_scores (fun i => sweepScore (p i) t)
  have equal := rank_tie_of_no_side pos bound e sorted bad
  let a := e ⟨k-1,by omega⟩
  let b := e ⟨k,bound⟩
  have different : a ≠ b := by
    intro ab
    have same := congrArg Fin.val (e.injective ab)
    change k - 1 = k at same
    omega
  have dx : (p a).1 - (p b).1 ≠ 0 := sub_ne_zero.mpr (fun same => different (xInj same))
  refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,?_⟩
  apply (div_eq_iff dx).mpr
  change projection (t,1) (p a) = projection (t,1) (p b) at equal
  simp only [projection,one_mul] at equal
  linarith

theorem failedSlopes_disjoint {n k : Nat} {p : Fin n → Point}
    (xInj : Function.Injective (fun i => (p i).1)) (pos : 0 < k) (bound : k + 1 < n)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0) :
    Disjoint (failedSlopes p k) (failedSlopes p (k+1)) := by
  classical
  rw [Finset.disjoint_left]
  intro t first second
  obtain ⟨e,sorted⟩ := sorted_scores (fun i => sweepScore (p i) t)
  have firstTie := rank_tie_of_no_side pos (show k < n by omega) e sorted
    ((mem_failedSlopes xInj pos (by omega) t).mp first)
  have secondTie := rank_tie_of_no_side (show 0 < k+1 by omega) bound e sorted
    ((mem_failedSlopes xInj (by omega) bound t).mp second)
  let a := e ⟨k-1,by omega⟩
  let b := e ⟨k,by omega⟩
  let c := e ⟨k+1,bound⟩
  have ab : a ≠ b := by
    intro eq
    have same := congrArg Fin.val (e.injective eq)
    change k - 1 = k at same
    omega
  have ac : a ≠ c := by
    intro eq
    have same := congrArg Fin.val (e.injective eq)
    change k - 1 = k + 1 at same
    omega
  have bc : b ≠ c := by
    intro eq
    have same := congrArg Fin.val (e.injective eq)
    change k = k + 1 at same
    omega
  have eqAB : projection (t,1) (p a) = projection (t,1) (p b) := firstTie
  have eqBC : projection (t,1) (p b) = projection (t,1) (p c) := by
    simpa [b,c] using secondTie
  have eqAC := eqAB.trans eqBC
  simp only [projection,one_mul] at eqAB eqAC
  apply general a b c ab ac bc
  unfold orient
  linear_combination ((p c).1 - (p a).1)*eqAB - ((p b).1 - (p a).1)*eqAC

def sweepDomain {n k : Nat} (p : Fin n → Point) (side : SizedSide n k) : Set ℝ :=
  {t | StrictSide p (t,1) side.val}

theorem isOpen_sweepDomain {n k : Nat} (p : Fin n → Point) (side : SizedSide n k) :
    IsOpen (sweepDomain p side) := by
  classical
  have eq : sweepDomain p side = ⋂ a ∈ side.val, ⋂ b ∈ side.valᶜ,
      {t | sweepScore (p a) t < sweepScore (p b) t} := by
    ext t
    simp [sweepDomain,StrictSide,sweepScore]
  rw [eq]
  refine isOpen_biInter_finset (fun a _ => isOpen_biInter_finset (fun b _ => ?_))
  apply isOpen_lt <;> unfold sweepScore projection <;> fun_prop

theorem ordConnected_sweepDomain {n k : Nat} (p : Fin n → Point) (side : SizedSide n k) :
    (sweepDomain p side).OrdConnected := by
  constructor
  intro x atX y atY z hz a ha b hb
  have left := atX a ha b hb
  have right := atY a ha b hb
  simp only [projection,one_mul] at left right ⊢
  by_cases ordering : (p a).1 ≤ (p b).1
  · have mul := mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr ordering)
    linarith
  · have mul := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr (le_of_not_ge ordering))
    linarith

theorem sweepDomain_unique {n k : Nat} {p : Fin n → Point} {a b : SizedSide n k} {t : ℝ}
    (atA : t ∈ sweepDomain p a) (atB : t ∈ sweepDomain p b) : a = b :=
  Subtype.ext (strictSide_unique (a.property.trans b.property.symm) atA atB)

noncomputable def sweepSidesEquiv {n k : Nat} {p : Fin n → Point}
    (xInj : Function.Injective (fun i => (p i).1)) (pos : 0 < k) (bound : k < n) :
    {s : SizedSide n k // (sweepDomain p s).Nonempty} ≃ Fin ((failedSlopes p k).card + 1) := by
  classical
  refine intervalStatesEquiv (sweepDomain p) (failedSlopes p k) (isOpen_sweepDomain p)
    (ordConnected_sweepDomain p) (fun t => ?_) sweepDomain_unique
  change t ∉ failedSlopes p k ↔ ∃ S : SizedSide n k, StrictSide p (t,1) S.val
  rw [mem_failedSlopes xInj pos bound t,not_not]

noncomputable def sweepPairsEquiv {n k : Nat} {p : Fin n → Point}
    (xInj : Function.Injective (fun i => (p i).1)) (pos : 0 < k) (bound : k + 1 < n) :
    {s : SizedSide n k × SizedSide n (k+1) //
      (sweepDomain p s.1 ∩ sweepDomain p s.2).Nonempty} ≃
        Fin ((failedSlopes p k ∪ failedSlopes p (k+1)).card + 1) := by
  classical
  refine intervalStatesEquiv (fun s : SizedSide n k × SizedSide n (k+1) =>
    sweepDomain p s.1 ∩ sweepDomain p s.2) _
    (fun s => (isOpen_sweepDomain p s.1).inter (isOpen_sweepDomain p s.2))
    (fun s => (ordConnected_sweepDomain p s.1).inter (ordConnected_sweepDomain p s.2)) ?_ ?_
  · intro t
    rw [Finset.mem_union, not_or, mem_failedSlopes xInj pos (show k < n by omega) t,
      mem_failedSlopes xInj (show 0 < k+1 by omega) bound t, not_not, not_not]
    constructor
    · rintro ⟨⟨left,atL⟩,⟨right,atR⟩⟩
      exact ⟨(left,right),atL,atR⟩
    · rintro ⟨⟨left,right⟩,atL,atR⟩
      exact ⟨⟨left,atL⟩,⟨right,atR⟩⟩
  · intro a b t atA atB
    exact Prod.ext (sweepDomain_unique atA.1 atB.1) (sweepDomain_unique atA.2 atB.2)

end ES79.Balanced
