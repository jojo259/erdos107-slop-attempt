import Hexagons.PathRules
import Std.Tactic.BVDecide.LRAT.Checker

/-! Interpreting the clauses of the sixteen-point chart calculation. -/
namespace ES79.Hexagons

open Std.Sat Std.Tactic.BVDecide.LRAT ES79.PathEncoding

def projectiveCNF : CNF Nat :=
  ⟨((certificateRows (include_str "generated/sixteen.clauses")).map fun row =>
    row.map fun lit => (lit.natAbs - 1, decide (0 < lit))).toArray⟩

private def projectiveSymbols : Array Atom :=
  ((certificateRows (include_str "generated/sixteen.variables")).map fun row =>
    decodeAtom (row.map Int.toNat)).toArray

private def projectiveSymbol (i : Nat) : Atom := projectiveSymbols[i]?.getD (.turn 0 0 0)

private def projectiveRules : List PathRule :=
  (certificateRows (include_str "generated/sixteen.rules")).map fun row => decodePathRule (row.map Int.toNat)

private theorem exact_projective_premises :
    projectiveCNF.clauses.toList.map (fun row => row.map (fun lit => (projectiveSymbol lit.1, lit.2))) =
      projectiveRules.map PathRule.clause := by native_decide

private theorem valid_projective_premises :
    projectiveRules.all (PathRule.valid 16 true) = true := by native_decide

theorem projective_exclusion_of_unsat (unsat : projectiveCNF.Unsat) (turn : Turn) :
    ¬ Avoidance 16 true turn :=
  no_avoidance_of_refutation projectiveSymbol projectiveRules projectiveCNF
    exact_projective_premises valid_projective_premises unsat

end ES79.Hexagons
