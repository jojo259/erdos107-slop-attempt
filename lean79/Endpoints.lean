import Exchange

namespace ES79

open ES8Geometry ES8BalancedGeometry ES8ActualRanks
open ES7Geometry ES7Residual ES7ThreeChain

noncomputable def cupEndpoints {n : ℕ} (c : Configuration n) (core : Finset ℕ) : Finset ℕ := by
  classical
  exact core.filter (EndsSix c.cup core)

theorem mem_cupEndpoints {n : ℕ} {c : Configuration n} {core : Finset ℕ} {a : ℕ} :
    a ∈ cupEndpoints c core ↔ a ∈ core ∧ EndsSix c.cup core a := by
  classical
  simp [cupEndpoints]

theorem right_root_selected {n : ℕ} {c : Configuration n} {selected : Finset ℕ}
    (scan : CupScan c selected)
    (noSixCap : ¬(colorConfig c.cup true).HasNCap 6 (Finset.range n))
    (noHept : ¬HasConvexHeptagon (Set.range c.point))
    {s : ℕ} (ending : EndsSix c.cup selected s) : RightRoot c.cup selected s := by
  obtain ⟨a,b,d,e,f,cup,inside⟩ := ending
  have noJunction := no_junction_selected scan noSixCap noHept
  have turns := cup
  simp only [Config.Cup.cons3, Config.Cup.pair, colorConfig] at turns
  obtain ⟨ab, abd, bd, bde, de, def', ef, efs, fs⟩ := turns
  intro q hq r hr sq qr
  cases sqr : c.cup s q r with
  | true => rfl
  | false =>
    exfalso
    cases fsq : c.cup f s q with
    | true =>
      apply noHept
      apply hasNCup_heptagon c
      apply chainOn_cup.mp
      refine ⟨[a,b,d,e,f,s,q], ?_, rfl, ?_⟩
      · simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
        exact ⟨ab, abd, bd, bde, de, def', ef, efs, fs, fsq, sq⟩
      · intro p hp
        apply scan.bounded
        simp at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact hq | exact inside _ (by simp)
    | false =>
      apply noJunction f
      refine ⟨[a,b,d], [q,r], e, s, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · change Chain c.cup true [a,b,d,e,f]
        simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
        exact ⟨ab, abd, bd, bde, de, def', ef⟩
      · change Chain c.cup false [f,s,q,r]
        simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
        exact ⟨fs, fsq, sq, sqr, qr⟩
      · intro p hp
        apply inside p
        simp at hp ⊢
        tauto
      · intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl | rfl
        all_goals first | exact hq | exact hr | exact inside _ (by simp)

/-- An ambient six-cup starting at `a,b` anchors every selected six-cup ending at `b`. -/
theorem anchor_selected {n : ℕ} {c : Configuration n} {selected : Finset ℕ}
    (scan : CupScan c selected) (noHept : ¬HasConvexHeptagon (Set.range c.point))
    {a b d e f g x y z u v : ℕ} (root : RightRoot c.cup selected a)
    (outgoing : Chain c.cup true [a,b,d,e,f,g]) (gn : g < n)
    (incoming : Chain c.cup true [x,y,z,u,v,b]) (inside : [x,y,z,u,v,b].In selected) : x = a := by
  have out := outgoing
  have inc := incoming
  simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig] at out inc
  obtain ⟨ab, abd, bd, bde, de, def', ef, efg, fg⟩ := out
  obtain ⟨xy, xyz, yz, yzu, zu, zuv, uv, uvb, vb⟩ := inc
  rcases lt_trichotomy x a with xa | equal | ax
  · cases turn : c.cup x a b with
    | false => exact False.elim (noHept (cup6_cap3 c x y z u v b a incoming xa ab turn (by omega)))
    | true =>
      exfalso
      apply noHept
      apply hasNCup_heptagon c
      apply chainOn_cup.mp
      refine ⟨[x,a,b,d,e,f,g], ?_, rfl, ?_⟩
      · simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
        exact ⟨xa, turn, ab, abd, bd, bde, de, def', ef, efg, fg⟩
      · intro p hp
        simp at hp
        exact Finset.mem_range.mpr (by omega)
  · exact equal
  · exfalso
    have turn := root x (inside x (by simp)) y (inside y (by simp)) ax xy
    apply noHept
    apply hasNCup_heptagon c
    apply chainOn_cup.mp
    refine ⟨[a,x,y,z,u,v,b], ?_, rfl, ?_⟩
    · simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
      exact ⟨ax, turn, xy, xyz, yz, yzu, zu, zuv, uv, uvb, vb⟩
    · intro p hp
      simp at hp
      exact Finset.mem_range.mpr (by omega)

theorem no_cup_off_endpoints {n : ℕ} (c : Configuration n) (core : Finset ℕ) :
    ¬ChainOn c.cup true 6 (core \ cupEndpoints c core) := by
  rintro ⟨points, cup, len, inside⟩
  obtain ⟨a,b,d,e,f,g,rfl⟩ := six_list cup len
  have gmem := Finset.mem_sdiff.mp (inside g (by simp))
  exact gmem.2 (mem_cupEndpoints.mpr ⟨gmem.1, a,b,d,e,f,cup,
    fun p hp => (Finset.mem_sdiff.mp (inside p hp)).1⟩)

theorem no_cup_off_anchored_endpoints {n : ℕ} {c : Configuration n} {core selected : Finset ℕ}
    (scan : CupScan c selected) (noHept : ¬HasConvexHeptagon (Set.range c.point))
    (subset : core ⊆ selected) {a b d e f g : ℕ} (ab : a ≠ b)
    (aEnd : a ∈ cupEndpoints c core) (root : RightRoot c.cup selected a)
    (outgoing : Chain c.cup true [a,b,d,e,f,g]) (gn : g < n) :
    ¬ChainOn c.cup true 6 (core \ (cupEndpoints c core).erase b) := by
  rintro ⟨points,cup,len,inside⟩
  obtain ⟨x,y,z,u,v,t,rfl⟩ := six_list cup len
  have tMem := Finset.mem_sdiff.mp (inside t (by simp))
  have prefix_in : [x,y,z,u,v,t].In core := fun p hp => (Finset.mem_sdiff.mp (inside p hp)).1
  have tEnd : t ∈ cupEndpoints c core := mem_cupEndpoints.mpr ⟨tMem.1,x,y,z,u,v,cup,prefix_in⟩
  have tb : t = b := by
    by_contra neq
    exact tMem.2 (Finset.mem_erase.mpr ⟨neq,tEnd⟩)
  subst t
  have xa := anchor_selected scan noHept root outgoing gn cup (fun p hp => subset (prefix_in p hp))
  subst x
  exact (Finset.mem_sdiff.mp (inside a (by simp))).2 (Finset.mem_erase.mpr ⟨ab,aEnd⟩)

theorem six_of_roots {turn : ℕ → ℕ → ℕ → Bool} {selected : Finset ℕ}
    {a b d e f g : ℕ} (ab : a < b) (bd : b < d) (de : d < e) (ef : e < f) (fg : f < g)
    (bm : b ∈ selected) (dm : d ∈ selected) (em : e ∈ selected)
    (fm : f ∈ selected) (gm : g ∈ selected)
    (ra : RightRoot turn selected a) (rb : RightRoot turn selected b)
    (rd : RightRoot turn selected d) (re : RightRoot turn selected e) :
    Chain turn true [a,b,d,e,f,g] := by
  simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
  exact ⟨ab, ra b bm d dm ab bd, bd, rb d dm e em bd de, de,
    rd e em f fm de ef, ef, re f fm g gm ef fg, fg⟩

end ES79
