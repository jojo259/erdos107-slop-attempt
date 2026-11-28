import MovingCore.Realization
import MovingCore.Replay

/-! The core obtained from the one-heptagon configuration by deleting labels 0, 16, 17 and 32. -/
namespace ES79.MovingCore

open ES8Geometry Std.Sat Std.Tactic.BVDecide.LRAT

def uniqueCore : Array (ℤ × ℤ) := parseCoordinates (include_str "generated/unique.xy")

private def atoms : Array Parity := parseAtoms (include_str "generated/unique.atoms")
private def inputs : List InputClause := parseInputs (include_str "generated/unique.premises")
private def proof : Array IntAction := parseProof (include_str "generated/unique.lrat")

private theorem inputs_checked : checkInputs uniqueCore atoms inputs = true := by native_decide

private theorem refutation_checked : (formula inputs).Unsat := by
  apply check_sound proof (formula inputs)
  native_decide

/-- Any four additions in general position to this 29-point order type force a convex heptagon. -/
theorem unique_core_four_additions {p : Nat → Point} (inj : Set.InjOn p {i | i < 33})
    (gp : LabelGeneral 33 p) (same : SameOldSigns 29 uniqueCore p) :
    ES7Geometry.HasConvexHeptagon (p '' {i | i < 33}) :=
  force_heptagon inputs_checked refutation_checked inj gp same

private theorem core_distinct : IntegerDistinct 29 uniqueCore := by native_decide
private theorem core_general : IntegerGeneral 29 uniqueCore := by native_decide
private theorem core_no_seven : searchSeven uniqueCore 29 = false := by native_decide

theorem unique_core_realized : ∃ p : Nat → Point, Set.InjOn p {i | i < 29} ∧
    LabelGeneral 29 p ∧ SameOldSigns 29 uniqueCore p ∧
    ¬ ES7Geometry.HasConvexHeptagon (p '' {i | i < 29}) := by
  refine ⟨realPoint uniqueCore,real_injective core_distinct,real_general core_general,?_,
    no_heptagon_of_search core_distinct core_general core_no_seven⟩
  intro a b c _ _ _
  rw [real_turn]
  exact_mod_cast (Iff.rfl : intTurn uniqueCore a b c < 0 ↔ intTurn uniqueCore a b c < 0)

end ES79.MovingCore
