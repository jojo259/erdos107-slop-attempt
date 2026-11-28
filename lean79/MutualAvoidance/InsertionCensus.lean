import Alternating.Choices
import Mathlib.Data.Fintype.Pi

/-! For a fixed convex hexagon in two three-point blocks, there are
nine unknown signs through a point on the inside of every block secant. -/
namespace ES79.MutualAvoidance

open ES79.Alternating

abbrev InsertionSigns := Fin 9 → Bool

def crossIndex (i j : Nat) (hi : i < 3) (hj : 3 ≤ j ∧ j < 6) : Fin 9 :=
  ⟨3*i+(j-3),by omega⟩

def insertionPair (flags : InsertionSigns) (i j : Nat) : Bool :=
  if hi : i < 3 then if hj : 3 ≤ j ∧ j < 6 then flags (crossIndex i j hi hj) else false else false

def insertionTurn (flags : InsertionSigns) (a b c : Nat) : Bool :=
  let word := sortLabels [a,b,c]
  let ordered := match word with
    | [i,j,6] => insertionPair flags i j
    | _ => false
  ordered ^^ inversionParity a b c

def insertionPlucker (flags : InsertionSigns) (p a b c d : Nat) : Bool :=
  let x := insertionTurn flags p a b ^^ insertionTurn flags p c d
  let y := !(insertionTurn flags p a c ^^ insertionTurn flags p b d)
  let z := insertionTurn flags p a d ^^ insertionTurn flags p b c
  !(x == y && y == z)

def insertionConsistent (flags : InsertionSigns) : Bool :=
  (choices 5 (List.range 7)).all fun five => five.all fun p =>
    match five.erase p with
    | [a,b,c,d] => insertionPlucker flags p a b c d
    | _ => false

def insertionInside (flags : InsertionSigns) : Bool :=
  (choices 3 (List.range 6)).any fun
    | [a,b,c] => !(insertionPair flags a b) && insertionPair flags a c && !(insertionPair flags b c)
    | _ => false

def insertionConvex (flags : InsertionSigns) : Bool :=
  (choices 3 (List.range 6)).all fun
    | [a,b,c] => !(insertionPair flags a b ^^ insertionPair flags a c ^^ insertionPair flags b c)
    | _ => false

theorem insertion_dichotomy_checked :
    ∀ flags : InsertionSigns, insertionConsistent flags = true →
      insertionInside flags = true ∨ insertionConvex flags = true := by native_decide

end ES79.MutualAvoidance
