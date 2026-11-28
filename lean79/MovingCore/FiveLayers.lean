import MovingCore.Realization
import MovingCore.Replay

/-! Four additions to the five-layer core with one innermost vertex deleted. -/
namespace ES79.MovingCore

open ES8Geometry Std.Sat Std.Tactic.BVDecide.LRAT

def fiveLayerCore : Array (ℤ × ℤ) := parseCoordinates (include_str "generated/five_layers.xy")

private def fiveLayerExtension : Array (ℤ × ℤ) :=
  parseCoordinates (include_str "generated/five_layers_extended.xy")

private def atoms : Array Parity := parseAtoms (include_str "generated/five_layers.atoms")
private def inputs : List InputClause := parseInputs (include_str "generated/five_layers.premises")
private def proof : Array IntAction := parseProof (include_str "generated/five_layers.lrat")

private theorem inputs_checked : checkInputs fiveLayerCore atoms inputs = true := by native_decide

private theorem refutation_checked : (formula inputs).Unsat := by
  apply check_sound proof (formula inputs)
  native_decide

/-- Any four additions in general position to the five-layer core force a convex heptagon,
even if all twenty-nine retained points move within their labelled order type. -/
theorem five_layer_core_four_additions {p : Nat → Point} (inj : Set.InjOn p {i | i < 33})
    (gp : LabelGeneral 33 p) (same : SameOldSigns 29 fiveLayerCore p) :
    ES7Geometry.HasConvexHeptagon (p '' {i | i < 33}) :=
  force_heptagon inputs_checked refutation_checked inj gp same

private theorem extension_distinct : IntegerDistinct 32 fiveLayerExtension := by native_decide
private theorem extension_general : IntegerGeneral 32 fiveLayerExtension := by native_decide
private theorem extension_signs : IntSignsAgree 29 fiveLayerCore fiveLayerExtension := by native_decide
private theorem extension_no_seven : searchSeven fiveLayerExtension 32 = false := by native_decide

/-- Three additions to this order type are possible without a convex heptagon. -/
theorem five_layer_core_three_additions : ∃ p : Nat → Point, Set.InjOn p {i | i < 32} ∧
    LabelGeneral 32 p ∧ SameOldSigns 29 fiveLayerCore p ∧
    ¬ ES7Geometry.HasConvexHeptagon (p '' {i | i < 32}) :=
  ⟨realPoint fiveLayerExtension,real_injective extension_distinct,real_general extension_general,
    same_real_signs extension_signs,no_heptagon_of_search extension_distinct extension_general extension_no_seven⟩

end ES79.MovingCore
