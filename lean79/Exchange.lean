import Scan

/-! The geometric exchange. Its finite exclusion is an explicit premise. -/

namespace ES79

open ES8Geometry ES8BalancedGeometry ES8ActualRanks ES8BaekGeometry ES8Subset
open ES7Geometry ES7Residual ES7ThreeChain

def CapFiveTo (turn : ℕ → ℕ → ℕ → Bool) (core : Finset ℕ) (last : ℕ) : Prop :=
  ∃ a b d e, Chain turn false [a, b, d, e, last] ∧ [a, b, d, e].In core

def CupSixTo (turn : ℕ → ℕ → ℕ → Bool) (core : Finset ℕ) (last : ℕ) : Prop :=
  ∃ a b d e f, Chain turn true [a, b, d, e, f, last] ∧ [a, b, d, e, f].In core

/-- The 15-point exclusion, lifted to a core with at least nine points. -/
def ExchangeForbidden : Prop := ∀ {n : ℕ} (c : Configuration n)
    (noSixCap : ¬(colorConfig c.cup true).HasNCap 6 (Finset.range n))
    (noHept : ¬HasConvexHeptagon (Set.range c.point))
    (core : Finset ℕ) (s q r u v t : ℕ),
    9 ≤ core.card → (∀ a ∈ core, a < s) → t < n →
    (¬ChainOn c.cup true 6 core) → (¬ChainOn c.cup false 5 (insert s core)) →
    Chain c.cup true [s, q, r, u, v, t] → CupSixTo c.cup core s →
    CapFiveTo c.cup core q → False

theorem last_of_new_chain {color : Bool} {turn : ℕ → ℕ → ℕ → Bool}
    {core : Finset ℕ} {a t : ℕ} {points : List ℕ}
    (before : ∀ v ∈ core, v < a) (chain : Chain turn color (points ++ [t]))
    (inside : (points ++ [t]).In (insert a core)) (newPoint : a ∈ points ++ [t]) : t = a := by
  by_contra different
  have atEnd : a ∈ points := by simpa [different, Ne.symm different] using newPoint
  have last_in := inside t (by simp)
  have lastBefore : t < a := before t ((Finset.mem_insert.mp last_in).resolve_left different)
  have order := (List.pairwise_append.mp chain.1.pairwise).2.2
  exact (not_lt_of_ge lastBefore.le) (order a atEnd t (by simp))

theorem new_chain_uses_insert {turn : ℕ → ℕ → ℕ → Bool} {color : Bool} {len a : ℕ}
    {core : Finset ℕ} {points : List ℕ} (chain : Chain turn color points)
    (length_eq : points.length = len) (inside : points.In (insert a core))
    (avoid : ¬ChainOn turn color len core) : a ∈ points := by
  by_contra absent
  apply avoid
  refine ⟨points, chain, length_eq, ?_⟩
  intro v hv
  exact (Finset.mem_insert.mp (inside v hv)).resolve_left fun eq => absent (eq ▸ hv)

theorem prefix_of_new_chain {turn : ℕ → ℕ → ℕ → Bool} {color : Bool} {a : ℕ}
    {core : Finset ℕ} {points : List ℕ} (chain : Chain turn color (points ++ [a]))
    (inside : (points ++ [a]).In (insert a core)) : points.In core := by
  intro v hv
  have inc := (List.pairwise_append.mp chain.1.pairwise).2.2 v hv a (by simp)
  exact (Finset.mem_insert.mp (inside v (by simp [hv]))).resolve_left (ne_of_lt inc)

theorem exchange_at {n : ℕ} {c : Configuration n} {selected core : Finset ℕ}
    (finite : ExchangeForbidden) (scan : CupScan c selected)
    (noSixCap : ¬(colorConfig c.cup true).HasNCap 6 (Finset.range n))
    (noHept : ¬HasConvexHeptagon (Set.range c.point))
    {s q r u v t : ℕ} (sSelected : s ∈ selected) (qtn : t < n)
    (size : 9 ≤ core.card) (before : ∀ a ∈ core, a < s)
    (noFive : ¬ChainOn c.cup false 5 core) (noSix : ¬ChainOn c.cup true 6 core)
    (witness : Chain c.cup true [s, q, r, u, v, t]) (incoming : CupSixTo c.cup core s) :
    (¬ChainOn c.cup false 5 (insert q core)) ∧ (¬ChainOn c.cup true 6 (insert q core)) := by
  have witnesses := witness
  simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig] at witnesses
  obtain ⟨sq, sqr, qr, qru, ru, ruv, uv, uvt, vt⟩ := witnesses
  have noFiveThroughS : ¬ChainOn c.cup false 5 (insert s core) := by
    rintro ⟨points, cap, len, inside⟩
    obtain ⟨a, b, d, e, last, rfl⟩ := list_five points len
    have uses := new_chain_uses_insert cap rfl inside noFive
    have eq : last = s := last_of_new_chain (points := [a, b, d, e]) before cap inside uses
    subst last
    exact no_ending_five_cap scan noSixCap noHept sSelected cap
  have before_q (a : ℕ) (ha : a ∈ core) : a < q := (before a ha).trans sq
  constructor
  · rintro ⟨points, cap, len, inside⟩
    obtain ⟨a, b, d, e, last, rfl⟩ := list_five points len
    have uses := new_chain_uses_insert cap rfl inside noFive
    have eq : last = q := last_of_new_chain (points := [a, b, d, e]) before_q cap inside uses
    subst last
    exact finite c noSixCap noHept core s q r u v t size before qtn noSix noFiveThroughS
      witness incoming ⟨a, b, d, e, cap, prefix_of_new_chain (points := [a,b,d,e]) cap inside⟩
  · rintro ⟨points, cup, len, inside⟩
    obtain ⟨a, b, d, e, f, last, rfl⟩ := six_list cup len
    have uses := new_chain_uses_insert cup rfl inside noSix
    have eq : last = q := last_of_new_chain (points := [a,b,d,e,f]) before_q cup inside uses
    subst last
    have below : a < s := before a (prefix_of_new_chain (points := [a,b,d,e,f]) cup inside a (by simp))
    have capTurn : c.cup a s q = false := by
      cases turn : c.cup a s q with
      | false => rfl
      | true =>
        exfalso
        apply noHept
        apply hasNCup_heptagon c
        apply chainOn_cup.mp
        refine ⟨[a,s,q,r,u,v,t], ?_, rfl, ?_⟩
        · simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
          exact ⟨below, turn, sq, sqr, qr, qru, ru, ruv, uv, uvt, vt⟩
        · intro p hp
          simp at hp
          exact Finset.mem_range.mpr (by omega)
    exact noHept (cup6_cap3 c a b d e f q s cup below sq capTurn (by omega))

theorem prefix25_has_sixCup {n : ℕ} {c : Configuration n} {selected core : Finset ℕ}
    (finite : ExchangeForbidden) (scan : CupScan c selected) (restricted : RestrictedBound 25)
    (noSixCap : ¬(colorConfig c.cup true).HasNCap 6 (Finset.range n))
    (noHept : ¬HasConvexHeptagon (Set.range c.point))
    (noFive : ¬ChainOn c.cup false 5 core) (size : core.card = 25) {s : ℕ}
    (sSelected : s ∈ selected) (before : ∀ a ∈ core, a < s) : ChainOn c.cup true 6 core := by
  classical
  by_contra noSix
  have insert_noFive : ¬ChainOn c.cup false 5 (insert s core) :=
    by
      rintro ⟨points, cap, len, inside⟩
      obtain ⟨a, b, d, e, last, rfl⟩ := list_five points len
      have uses := new_chain_uses_insert cap rfl inside noFive
      have eq : last = s := last_of_new_chain (points := [a,b,d,e]) before cap inside uses
      subst last
      exact no_ending_five_cap scan noSixCap noHept sSelected cap
  have newS : s ∉ core := fun hs => (lt_irrefl s) (before s hs)
  have prefixBound : core ⊆ Finset.range n := by
    intro a ha
    exact Finset.mem_range.mpr ((before a ha).trans (Finset.mem_range.mp (scan.bounded sSelected)))
  have inRangeS : insert s core ⊆ Finset.range n :=
    Finset.insert_subset_iff.mpr ⟨scan.bounded sSelected, prefixBound⟩
  have incoming : CupSixTo c.cup core s := by
    have hasSix : ChainOn c.cup true 6 (insert s core) := by
      by_contra avoid
      have count := restricted_card c restricted inRangeS insert_noFive avoid noHept
      rw [Finset.card_insert_of_notMem newS, size] at count
      omega
    obtain ⟨points, cup, len, inside⟩ := hasSix
    obtain ⟨a,b,d,e,f,last,rfl⟩ := six_list cup len
    have uses := new_chain_uses_insert cup rfl inside noSix
    have eq : last = s := last_of_new_chain (points := [a,b,d,e,f]) before cup inside uses
    subst last
    exact ⟨a,b,d,e,f,cup,prefix_of_new_chain (points := [a,b,d,e,f]) cup inside⟩
  obtain ⟨q,r,u,v,t,outgoing,outside⟩ := scan.starts s sSelected
  have tn := Finset.mem_range.mp (Finset.mem_sdiff.mp (outside t (by simp))).1
  have qn := (Finset.mem_sdiff.mp (outside q (by simp))).1
  have newQ : q ∉ core := by
    intro h
    have order := (List.pairwise_cons.mp outgoing.1.pairwise).1 q (by simp)
    exact (not_lt_of_ge order.le) (before q h)
  have exc := exchange_at finite scan noSixCap noHept sSelected tn (by omega)
    before noFive noSix outgoing incoming
  have inRangeQ : insert q core ⊆ Finset.range n :=
    Finset.insert_subset_iff.mpr ⟨qn, prefixBound⟩
  have count := restricted_card c restricted inRangeQ exc.1 exc.2 noHept
  rw [Finset.card_insert_of_notMem newQ, size] at count
  omega

end ES79
