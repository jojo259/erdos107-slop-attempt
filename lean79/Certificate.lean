import Std.Tactic.BVDecide.LRAT.Checker

/-! The archived 15-point refutation checked by Lean's verified LRAT checker. -/

namespace ES79

open Std.Sat Std.Tactic.BVDecide.LRAT

def certificateRows (data : String) : List (List Int) :=
  ((data.splitOn "\n").filter (· != "")).map fun line =>
    (line.splitOn " ").filterMap String.toInt?

def exchangeCNF : CNF Nat :=
  ⟨((certificateRows (include_str "generated/exchange.clauses")).map fun row =>
    row.map fun lit => (lit.natAbs - 1, decide (0 < lit))).toArray⟩

private def action (row : List Int) : IntAction :=
  let id := (row.headD 0).natAbs
  let clause := (row.drop 1).takeWhile (· != 0)
  let hints := ((((row.drop 1).dropWhile (· != 0)).drop 1).takeWhile (· != 0)).map Int.natAbs
  if clause.isEmpty then .addEmpty id hints.toArray
  else .addRup id clause.toArray hints.toArray

def exchangeProof : Array IntAction :=
  ((certificateRows (include_str "generated/exchange.lrat")).map action).toArray

/-- The frozen path encoding is unsatisfiable. The semantic interpretation of its clauses
is a separate part of the geometric argument. -/
theorem exchangeCNF_unsat : exchangeCNF.Unsat := by
  apply check_sound exchangeProof exchangeCNF
  native_decide

#print axioms exchangeCNF_unsat

end ES79
