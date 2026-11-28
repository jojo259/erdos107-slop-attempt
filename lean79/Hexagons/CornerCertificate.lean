import Hexagons.CornerPremises
import Std.Tactic.BVDecide.LRAT.Parser

/-! Replay of the anchored five-cap refutation. -/
namespace ES79.Hexagons

open Std.Sat Std.Tactic.BVDecide.LRAT ES79.PathEncoding

private def cornerRefutation : Array IntAction :=
  let text := include_str "../../.es7-lean-deps/hexagon-work/corners16-lean.lrat"
  (parseLRATProof text.toUTF8).toOption.getD #[]

theorem cornerCNF_unsat : cornerCNF.Unsat := by
  apply check_sound cornerRefutation cornerCNF
  native_decide

theorem sixteen_corner_exclusion (turn : Turn) : ¬ CornerAvoidance turn :=
  corner_exclusion_of_unsat cornerCNF_unsat turn

end ES79.Hexagons
