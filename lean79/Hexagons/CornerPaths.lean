import Hexagons.DeletionReduction
import Hexagons.PathRules

/-! Finite path premises for the chart of three compulsory corners. -/
namespace ES79.Hexagons

open ES8Geometry ES8BalancedGeometry ES8ActualRanks ES79.PathEncoding

private theorem cap_path_uses_endpoints {chart : Configuration 16} (required : BothEndpointsCompulsory chart)
    {a i b : Nat} (bound : b < 16) (path : Path chart.cup false a i b 5) : a = 0 ∧ b = 15 := by
  classical
  obtain ⟨inner,chain,length,inside⟩ := path_as_chain path
  let word := a :: (inner ++ [i,b])
  have subset : word.toFinset ⊆ Finset.range 16 := fun v mem =>
    Finset.mem_range.mpr ((inside v (List.mem_toFinset.mp mem)).trans_lt bound)
  obtain ⟨zero,fifteen⟩ := required word.toFinset subset
    ⟨word,chain,length,fun _ mem => List.mem_toFinset.mpr mem⟩
  have front : a = 0 := by
    have z : 0 = a ∨ 0 ∈ inner ++ [i,b] := by
      exact List.mem_cons.mp (List.mem_toFinset.mp zero)
    rcases z with same | later
    · exact same.symm
    · have impossible : a < 0 := List.rel_of_pairwise_cons chain.1.pairwise later
      omega
  have back := inside 15 (List.mem_toFinset.mp fifteen)
  exact ⟨front, by omega⟩

private theorem spanning_path (chart : Configuration 16) (required : BothEndpointsCompulsory chart)
    (someCap : ChainOn chart.cup false 5 (Finset.range 16)) :
    ∃ j, Path chart.cup false 0 j 15 5 := by
  obtain ⟨a,b,c,cap,_⟩ := spanning_cap_word chart required someCap
  have neg := (false_cup_iff_cap _ _).mpr cap
  obtain ⟨left,first,tail⟩ := Config.Cup.cons3.mp neg
  obtain ⟨middle,second,lastTwo⟩ := Config.Cup.cons3.mp tail
  obtain ⟨right,third,ends⟩ := Config.Cup.cons3.mp lastTwo
  have endOrder := Config.Cup.pair.mp ends
  exact ⟨c, .step (.step (.base left middle first) right second) endOrder third⟩

structure CornerAvoidance (turn : Turn) : Prop where
  noHexagon : Avoidance 16 false turn
  chord : ∀ i, 0 < i → i < 15 → turn 0 i 15 = false
  ends : ∀ a i b, b < 16 → Path turn false a i b 5 → a = 0 ∧ b = 15
  spanning : ∃ j, Path turn false 0 j 15 5

theorem corner_avoidance_of_chart (chart : Configuration 16)
    (noHexagon : ¬ HasConvexHexagon (Set.range chart.point))
    (required : BothEndpointsCompulsory chart)
    (someCap : ChainOn chart.cup false 5 (Finset.range 16)) : CornerAvoidance chart.cup where
  noHexagon := ⟨configuration_ordered_signs chart,fun found => noHexagon (hasNGon_hexagon chart found),
    fun impossible => by cases impossible⟩
  chord := chord_above_of_compulsory_cap chart noHexagon required someCap
  ends := fun _ _ _ => cap_path_uses_endpoints required
  spanning := spanning_path chart required someCap

theorem corner_chart_exclusion (projective : ∀ turn, ¬ Avoidance 16 true turn)
    (corner : ∀ turn, ¬ CornerAvoidance turn) (chart : Configuration 16)
    (noHexagon : ¬ HasConvexHexagon (Set.range chart.point)) (required : BothEndpointsCompulsory chart) :
    False := by
  by_cases cap : ChainOn chart.cup false 5 (Finset.range 16)
  · exact corner chart.cup (corner_avoidance_of_chart chart noHexagon required cap)
  · apply projective chart.cup
    exact ⟨configuration_ordered_signs chart,fun found => noHexagon (hasNGon_hexagon chart found),
      fun _ found => cap (chainOn_cap.mpr found)⟩

inductive CornerRule where
  | path (rule : PathRule)
  | chord (i : Nat)
  | spanning
  | excludes (a b : Nat)

def CornerRule.clause : CornerRule → List Lit
  | .path rule => rule.clause
  | .chord i => [(.turn 0 i 15,false)]
  | .spanning => [(.span false 0 15 5,true)]
  | .excludes a b => [(.span false a b 5,false)]

def CornerRule.valid : CornerRule → Bool
  | .path rule => rule.valid 16 false
  | .chord i => decide (0 < i ∧ i < 15)
  | .spanning => true
  | .excludes a b => decide (b < 16 ∧ (a ≠ 0 ∨ b ≠ 15))

theorem CornerRule.sound {turn : Turn} (avoid : CornerAvoidance turn) (rule : CornerRule)
    (valid : rule.valid = true) : ∃ lit ∈ rule.clause, value turn lit.1 = lit.2 := by
  classical
  cases rule with
  | path rule => exact PathRule.sound avoid.noHexagon rule valid
  | chord i =>
    simp only [CornerRule.valid, decide_eq_true_eq] at valid
    exact ⟨(.turn 0 i 15,false), by simp [CornerRule.clause], avoid.chord i valid.1 valid.2⟩
  | spanning =>
    exact ⟨(.span false 0 15 5,true), by simp [CornerRule.clause], by simpa [value] using avoid.spanning⟩
  | excludes a b =>
    simp only [CornerRule.valid, decide_eq_true_eq] at valid
    have notSpan : ¬ ∃ j, Path turn false a j b 5 := by
      rintro ⟨j,p⟩
      obtain ⟨start,finish⟩ := avoid.ends a j b valid.1 p
      exact (valid.2.resolve_left (not_not.mpr start)) finish
    exact ⟨(.span false a b 5,false), by simp [CornerRule.clause], by simp [value,notSpan]⟩

def decodeCornerRule : List Nat → CornerRule
  | [5,i] => .chord i
  | [6] => .spanning
  | [7,a,b] => .excludes a b
  | row => .path (decodePathRule row)

open Std.Sat

theorem no_corner_avoidance_of_refutation {turn : Turn}
    (symbols : Nat → Atom) (rules : List CornerRule) (cnf : CNF Nat)
    (premises : cnf.clauses.toList.map (fun row => row.map (fun lit => (symbols lit.1, lit.2))) =
      rules.map CornerRule.clause)
    (checked : rules.all CornerRule.valid = true) (unsatisfiable : cnf.Unsat) :
    ¬ CornerAvoidance turn := by
  intro avoid
  classical
  let assignment (i : Nat) : Bool := value turn (symbols i)
  have satisfied : cnf.eval assignment = true := by
    rw [CNF.eval, ← Array.all_toList, List.all_eq_true]
    intro clause inCNF
    let symbolic := fun lit : Nat × Bool => (symbols lit.1, lit.2)
    have member : clause.map symbolic ∈ rules.map CornerRule.clause := by
      rw [← premises]
      exact List.mem_map.mpr ⟨clause,inCNF,rfl⟩
    obtain ⟨rule,inRules,same⟩ := List.mem_map.mp member
    obtain ⟨one,inClause,signed⟩ := CornerRule.sound avoid rule (List.all_eq_true.mp checked rule inRules)
    rw [same] at inClause
    obtain ⟨original,originalMem,rfl⟩ := List.mem_map.mp inClause
    rw [CNF.Clause.eval, List.any_eq_true]
    exact ⟨original,originalMem,by simpa [assignment,symbolic] using signed⟩
  rw [unsatisfiable assignment] at satisfied
  contradiction

end ES79.Hexagons
