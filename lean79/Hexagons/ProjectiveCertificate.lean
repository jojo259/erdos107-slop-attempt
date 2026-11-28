import Hexagons.ProjectivePremises
import Std.Tactic.BVDecide.LRAT.Parser

/-! Replay of the sixteen-point projective refutation. -/
namespace ES79.Hexagons

open Std.Sat Std.Tactic.BVDecide.LRAT ES79.PathEncoding

private def projectiveRefutation : Array IntAction :=
  let text := include_str "../../.es7-lean-deps/hexagon-work/hexagon16-lean.lrat"
  (parseLRATProof text.toUTF8).toOption.getD #[]

theorem projectiveCNF_unsat : projectiveCNF.Unsat := by
  apply check_sound projectiveRefutation projectiveCNF
  native_decide

theorem sixteen_projective_exclusion (turn : Turn) : ¬ Avoidance 16 true turn :=
  projective_exclusion_of_unsat projectiveCNF_unsat turn

end ES79.Hexagons
