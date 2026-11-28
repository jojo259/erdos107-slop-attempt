import Balanced.RemovableCorners

/-! Every strict seventeen-side has exactly two removals in the branch
where all strict sixteen-sides avoid hexagons. -/
namespace ES79.Balanced

open ES8Geometry ES79.Hexagons

noncomputable def removables (p : Fin 33 → Point) (V : LargeSide) : Finset (Fin 33) := by
  classical
  exact Finset.univ.filter (Removable p V)

theorem mem_removables {p : Fin 33 → Point} {V : LargeSide} {b : Fin 33} :
    b ∈ removables p V ↔ Removable p V b := by
  classical
  simp [removables]

private theorem belongs_to_large_side {p : Fin 33 → Point} {V : LargeSide} {b : Fin 33}
    (rem : Removable p V b) : b ∈ V.val := by
  obtain ⟨_,_,mem,_⟩ := rem
  exact mem

private theorem erase_different {S : Finset (Fin 33)} {a b : Fin 33} (ha : a ∈ S)
    (equal : S.erase a = S.erase b) : a = b := by
  by_contra other
  have contradiction := Finset.mem_erase.mpr ⟨other,ha⟩
  rw [← equal] at contradiction
  exact Finset.notMem_erase a S contradiction

open Classical in
theorem card_fiber_of_cutPairs (p : Fin 33 → Point) (V : LargeSide) :
    ((cutPairs p).filter (fun t => t.2 = V)).card = (removables p V).card := by
  classical
  symm
  refine Finset.card_bij (fun b hb => (⟨V.val.erase b,?_⟩,V)) ?_ ?_ ?_
  · have mem := belongs_to_large_side (mem_removables.mp hb)
    rw [Finset.card_erase_of_mem mem,V.property]
  · intro b hb
    obtain ⟨U,equal,pair⟩ := small_side_of_removable (mem_removables.mp hb)
    apply Finset.mem_filter.mpr
    refine ⟨?_,rfl⟩
    rwa [← (Subtype.ext equal : U = ⟨V.val.erase b,_⟩)]
  · intro a ha b hb same
    apply erase_different (belongs_to_large_side (mem_removables.mp ha))
    exact congrArg (fun t : CutPair => t.1.val) same
  · rintro ⟨U,W⟩ mem
    obtain ⟨pair,equal⟩ := Finset.mem_filter.mp mem
    change W = V at equal
    subst W
    obtain ⟨b,erased,rem⟩ := removable_of_pair pair
    exact ⟨b,mem_removables.mpr rem,Prod.ext (Subtype.ext erased.symm) rfl⟩

private theorem removables_card_le_two {p : Fin 33 → Point} (V : LargeSide)
    (inj : Function.Injective p)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (noSmall : ∀ (U : SmallSide) u, StrictSide p u U.val →
      ¬ HasConvexHexagon (p '' (↑U.val : Set (Fin 33)))) : (removables p V).card ≤ 2 := by
  classical
  by_contra! more
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp more
  exact (at_most_two_removable V inj general noSmall a b c
    (mem_removables.mp ha) (mem_removables.mp hb) (mem_removables.mp hc)).elim ab (Or.elim · ac bc)

private theorem card_cutPairs_eq_sum (p : Fin 33 → Point) :
    (cutPairs p).card = ∑ W ∈ largeSides p, (removables p W).card := by
  classical
  have mapped : ((cutPairs p) : Set CutPair).MapsTo Prod.snd (largeSides p) := by
    intro pair mem
    obtain ⟨u,_,large⟩ := (mem_cutPairs (p := p) (s := pair)).mp mem
    exact (mem_largeSides (p := p) (s := pair.2)).mpr ⟨u,large⟩
  rw [Finset.card_eq_sum_card_fiberwise mapped]
  exact Finset.sum_congr rfl (fun W _ => card_fiber_of_cutPairs p W)

private theorem constant_of_sum_eq {α : Type*} {S : Finset α} {f : α → ℕ} (n : ℕ)
    (bound : ∀ a ∈ S, f a ≤ n) (total : (∑ a ∈ S, f a) = S.card * n)
    {a : α} (inS : a ∈ S) : f a = n := by
  apply le_antisymm (bound a inS)
  by_contra! low
  have strict : (∑ b ∈ S, f b) < ∑ _ ∈ S, n := Finset.sum_lt_sum bound ⟨a,inS,low⟩
  rw [total,Finset.sum_const,nsmul_eq_mul] at strict
  exact (lt_irrefl _) strict

theorem exactly_two_removable {p : Fin 33 → Point}
    (xInj : Function.Injective (fun i => (p i).1))
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (noSmall : ∀ (U : SmallSide) u, StrictSide p u U.val →
      ¬ HasConvexHexagon (p '' (↑U.val : Set (Fin 33))))
    {V : LargeSide} (large : V ∈ largeSides p) : (removables p V).card = 2 := by
  have inj : Function.Injective p := fun a b equal => xInj (congrArg Prod.fst equal)
  apply constant_of_sum_eq 2 (fun W _ => removables_card_le_two W inj general noSmall) _ large
  exact (card_cutPairs_eq_sum p).symm.trans ((card_cutPairs xInj general).trans (Nat.mul_comm _ _))

end ES79.Balanced
