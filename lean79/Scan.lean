import Geometry
import Selection

namespace ES79

open ES8Geometry ES8BalancedGeometry ES8ActualRanks ES8Subset
open ES7Geometry ES7Residual ES7ThreeChain

/-- The two invariants produced by the scan on an ordered configuration. -/
structure CupScan {n : ℕ} (c : Configuration n) (selected : Finset ℕ) : Prop where
  bounded : selected ⊆ Finset.range n
  complement : ¬ChainOn c.cup true 6 (Finset.range n \ selected)
  starts : ∀ a ∈ selected, ∃ b d e f g, Chain c.cup true [a, b, d, e, f, g] ∧
    [b, d, e, f, g].In (Finset.range n \ selected)

theorem exists_cupScan {n : ℕ} (c : Configuration n) : ∃ selected, CupScan c selected := by
  classical
  let edge (vertices : Finset ℕ) : Prop :=
    ∃ points : List ℕ, Chain c.cup true points ∧ points.length = 6 ∧ points.toFinset = vertices
  have edge_nonempty : ¬edge ∅ := by
    rintro ⟨points, _, len, empty⟩
    obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < points.length)
    have : a ∈ (a :: rest).toFinset := by simp
    simpa [empty] using this
  obtain ⟨selected, scan⟩ := exists_greedySelection edge edge_nonempty (Finset.range n)
  refine ⟨selected, scan.subset, ?_, ?_⟩
  · rintro ⟨points, chain, len, inside⟩
    exact scan.avoids (fun _ h => inside _ (List.mem_toFinset.mp h)) ⟨points, chain, len, rfl⟩
  · intro a ha
    obtain ⟨vertices, ⟨points, chain, len, rfl⟩, mem, inside, order⟩ := scan.witnesses a ha
    obtain ⟨first, b, d, e, f, g, rfl⟩ := six_list chain len
    have inc := chain.1.pairwise
    have ai : a ∈ [first, b, d, e, f, g] := List.mem_toFinset.mp mem
    have first_le : first ≤ a := by
      rcases List.mem_cons.mp ai with eq | rest
      · omega
      · exact ((List.pairwise_cons.mp inc).1 _ rest).le
    have eq : first = a := by
      by_contra different
      have firstIn : first ∈ ([first, b, d, e, f, g] : List ℕ).toFinset.erase a := by
        exact Finset.mem_erase.mpr ⟨different, by simp⟩
      exact (not_lt_of_ge first_le) (order first firstIn)
    subst first
    refine ⟨b, d, e, f, g, chain, ?_⟩
    intro x hx
    have ax := (List.pairwise_cons.mp inc).1 x hx
    exact inside (Finset.mem_erase.mpr ⟨ne_of_gt ax, List.mem_toFinset.mpr (by simp [hx])⟩)

section Geometry

variable {n : ℕ} {c : Configuration n} {selected : Finset ℕ}

theorem no_ending_five_cap (scan : CupScan c selected)
    (noSixCap : ¬(colorConfig c.cup true).HasNCap 6 (Finset.range n))
    (noHept : ¬HasConvexHeptagon (Set.range c.point))
    {a b d e h : ℕ} (hh : h ∈ selected) (cap : Chain c.cup false [a, b, d, e, h]) : False := by
  obtain ⟨p, q, r, s, t, cup, inside⟩ := scan.starts h hh
  have hcap := cap
  have hcup := cup
  simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig] at hcap hcup
  obtain ⟨ab, abd, bd, bde, de, deh, eh⟩ := hcap
  obtain ⟨hp, hpq, pq, pqr, qr, qrs, rs, rst, st⟩ := hcup
  have tn := Finset.mem_range.mp (Finset.mem_sdiff.mp (inside t (by simp))).1
  cases turn : c.cup e h p with
  | false =>
    apply noSixCap
    apply chainOn_cap.mp
    refine ⟨[a, b, d, e, h, p], ?_, rfl, ?_⟩
    · simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
      exact ⟨ab, abd, bd, bde, de, deh, eh, turn, hp⟩
    · intro v hv
      simp at hv
      exact Finset.mem_range.mpr (by omega)
  | true =>
    apply noHept
    apply hasNCup_heptagon c
    apply chainOn_cup.mp
    refine ⟨[e, h, p, q, r, s, t], ?_, rfl, ?_⟩
    · simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
      exact ⟨eh, turn, hp, hpq, pq, pqr, qr, qrs, rs, rst, st⟩
    · intro v hv
      simp at hv
      exact Finset.mem_range.mpr (by omega)

theorem no_five_caps_selected (scan : CupScan c selected)
    (noSixCap : ¬(colorConfig c.cup true).HasNCap 6 (Finset.range n))
    (noHept : ¬HasConvexHeptagon (Set.range c.point)) : ¬ChainOn c.cup false 5 selected := by
  rintro ⟨points, cap, len, inside⟩
  obtain ⟨a, b, d, e, h, rfl⟩ := list_five points len
  exact no_ending_five_cap scan noSixCap noHept (inside h (by simp)) cap

theorem no_junction_selected (scan : CupScan c selected)
    (noSixCap : ¬(colorConfig c.cup true).HasNCap 6 (Finset.range n))
    (noHept : ¬HasConvexHeptagon (Set.range c.point)) : ES7Subset.NoJunctionOn c.cup selected := by
  intro h hh
  obtain ⟨before, after, penultimate, next, inLen, outLen, inCup, outCap, inMem, outMem⟩ := hh
  have beforeLen : before.length = 3 := by simp at inLen; omega
  have afterLen : after.length = 2 := by simp at outLen; omega
  obtain ⟨a, before, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < before.length)
  simp only [List.length_cons] at beforeLen
  obtain ⟨b, before, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < before.length)
  simp only [List.length_cons] at beforeLen
  obtain ⟨d, before, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < before.length)
  simp only [List.length_cons] at beforeLen
  obtain ⟨e, after, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < after.length)
  simp only [List.length_cons] at afterLen
  obtain ⟨f, after, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < after.length)
  simp only [List.length_cons] at afterLen
  have beforeEmpty : before = [] := List.length_eq_zero_iff.mp (by omega)
  have afterEmpty : after = [] := List.length_eq_zero_iff.mp (by omega)
  subst before
  subst after
  change Chain c.cup true [a, b, d, penultimate, h] at inCup
  change Chain c.cup false [h, next, e, f] at outCap
  have hSel : h ∈ selected := inMem h (by simp)
  have fSel : f ∈ selected := outMem f (by simp)
  obtain ⟨p, q, r, s, t, cup, fTail⟩ := scan.starts f fSel
  obtain ⟨j, k, l, m, u, hCup, hTail⟩ := scan.starts h hSel
  have tBound := Finset.mem_range.mp (Finset.mem_sdiff.mp (fTail t (by simp))).1
  have uBound := Finset.mem_range.mp (Finset.mem_sdiff.mp (hTail u (by simp))).1
  have hBound := Finset.mem_range.mp (scan.bounded hSel)
  have nextIn : next ∈ selected := outMem next (by simp)
  have next_ne_u : next ≠ u := fun eq => (Finset.mem_sdiff.mp (hTail u (by simp))).2 (eq ▸ nextIn)
  have capTurns := outCap
  have cupTurns := cup
  simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig] at capTurns cupTurns
  obtain ⟨hn, hne, ne, nef, ef⟩ := capTurns
  obtain ⟨fp, fpq, pq, pqr, qr, qrs, rs, rst, st⟩ := cupTurns
  cases turn : c.cup e f p with
  | false =>
    have extended : Chain c.cup false [h, next, e, f, p] := by
      simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
      exact ⟨hn, hne, ne, nef, ef, turn, fp⟩
    exact three_chain c a b d penultimate h next e f p j k l m u inCup extended hCup
      hBound (by omega) uBound next_ne_u noSixCap noHept
  | true =>
    apply noHept
    apply hasNCup_heptagon c
    apply chainOn_cup.mp
    refine ⟨[e, f, p, q, r, s, t], ?_, rfl, ?_⟩
    · simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
      exact ⟨ef, turn, fp, fpq, pq, pqr, qr, qrs, rs, rst, st⟩
    · intro v hv
      simp at hv
      exact Finset.mem_range.mpr (by omega)

end Geometry

end ES79
