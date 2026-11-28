import Hexagons.CornerPaths
import Std.Tactic.BVDecide.LRAT.Checker

/-! Interpreting the clauses of the anchored five-cap case. -/
namespace ES79.Hexagons

open Std.Sat ES79.PathEncoding

def cornerCNF : CNF Nat :=
  ⟨((certificateRows (include_str "generated/corners.clauses")).map fun row =>
    row.map fun lit => (lit.natAbs - 1, decide (0 < lit))).toArray⟩

private def cornerSymbols : Array Atom :=
  ((certificateRows (include_str "generated/corners.variables")).map fun row =>
    decodeAtom (row.map Int.toNat)).toArray

private def cornerSymbol (i : Nat) : Atom := cornerSymbols[i]?.getD (.turn 0 0 0)

private def cornerRules : List CornerRule :=
  (certificateRows (include_str "generated/corners.rules")).map fun row => decodeCornerRule (row.map Int.toNat)

private theorem exact_corner_premises :
    cornerCNF.clauses.toList.map (fun row => row.map (fun lit => (cornerSymbol lit.1, lit.2))) =
      cornerRules.map CornerRule.clause := by native_decide

private theorem valid_corner_premises : cornerRules.all CornerRule.valid = true := by native_decide

theorem corner_exclusion_of_unsat (unsat : cornerCNF.Unsat) (turn : Turn) : ¬ CornerAvoidance turn :=
  no_corner_avoidance_of_refutation cornerSymbol cornerRules cornerCNF
    exact_corner_premises valid_corner_premises unsat

end ES79.Hexagons
