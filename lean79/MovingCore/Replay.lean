import MovingCore.Clauses
import Certificate
import Std.Tactic.BVDecide.LRAT.Parser

/-! Connect the geometric input checker to Lean's LRAT checker. -/
namespace ES79.MovingCore

open ES8Geometry Std.Sat Std.Tactic.BVDecide.LRAT

private def triples : List Int → List (List Nat)
  | a::b::c::rest => [a.toNat,b.toNat,c.toNat] :: triples rest
  | _ => []

def parseCoordinates (input : String) : Array (ℤ × ℤ) :=
  ((ES79.certificateRows input).filterMap fun
    | [x,y] => some (x,y)
    | _ => none).toArray

def parseAtoms (input : String) : Array Parity :=
  ((ES79.certificateRows input).map fun row => ⟨row.headD 0 != 0, triples (row.drop 1)⟩).toArray

structure InputClause where
  reason : Reason
  literals : List (Literal Nat)

private def literal (n : Int) : Literal Nat := (n.natAbs - 1, decide (0 < n))

private def parseClause : List Int → InputClause
  | 0::lits => ⟨.tautology,lits.map literal⟩
  | tag::a::b::c::d::lits =>
    if tag == 1 || tag == 2 then
      ⟨.circuit (tag == 1) a.toNat b.toNat c.toNat d.toNat,lits.map literal⟩
    else match lits with
      | e::rest =>
        if tag == 3 || tag == 4 then
          ⟨.transitivity (tag == 4) a.toNat b.toNat c.toNat d.toNat e.toNat,rest.map literal⟩
        else match rest with
          | f::g::lits =>
            if tag == 5 then
              ⟨.seven ([a,b,c,d,e,f,g].map Int.toNat),lits.map literal⟩
            else ⟨.seven [],[]⟩
          | _ => ⟨.seven [],[]⟩
      | _ => ⟨.seven [],[]⟩
  | _ => ⟨.seven [],[]⟩

def parseInputs (data : String) : List InputClause := (ES79.certificateRows data).map parseClause

def formula (rows : List InputClause) : CNF Nat := ⟨(rows.map InputClause.literals).toArray⟩

def parseProof (data : String) : Array IntAction := (parseLRATProof data.toUTF8).toOption.getD #[]

private def lookup (table : Array Parity) (i : Nat) : Parity := table[i]?.getD ⟨true,[]⟩

private def meaning (table : Array Parity) (lit : Literal Nat) : Parity :=
  if lit.2 then lookup table lit.1 else (lookup table lit.1).flip

def checkInputs (coords : Array (ℤ × ℤ)) (table : Array Parity) (rows : List InputClause) : Bool :=
  rows.all fun row => checkClause coords (row.literals.map (meaning table)) row.reason

theorem force_heptagon {coords : Array (ℤ × ℤ)} {table : Array Parity} {rows : List InputClause}
    (checks : checkInputs coords table rows = true) (refuted : (formula rows).Unsat)
    {p : Nat → Point} (inj : Set.InjOn p {i | i < 33}) (gp : LabelGeneral 33 p)
    (same : SameOldSigns 29 coords p) : ES7Geometry.HasConvexHeptagon (p '' {i | i < 33}) := by
  classical
  by_contra avoid
  let assignment (i : Nat) := (lookup table i).positive (realSigns p)
  have sat : (formula rows).eval assignment = true := by
    rw [CNF.eval, ← Array.all_toList, List.all_eq_true]
    intro clause member
    change clause ∈ rows.map InputClause.literals at member
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp member
    obtain ⟨q,hq,positive⟩ := checkClause_sound same gp inj avoid (List.all_eq_true.mp checks row hrow)
    obtain ⟨raw,hr,rfl⟩ := List.mem_map.mp hq
    rw [CNF.Clause.eval,List.any_eq_true]
    refine ⟨raw,hr,?_⟩
    obtain ⟨index,polarity⟩ := raw
    cases polarity
    · simp only [meaning, Bool.false_eq_true, if_false, Parity.positive, Parity.negative_flip,
        Bool.not_not] at positive
      simp [assignment,Parity.positive,positive]
    · simpa [meaning,assignment] using positive
  rw [refuted assignment] at sat
  contradiction

end ES79.MovingCore
