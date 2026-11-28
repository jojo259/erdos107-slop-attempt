import Certificate
import Mathlib.Data.List.Sublists
import Mathlib.Tactic

/-! Independent semantics for the premises used by the 15-point LRAT certificate. -/

namespace ES79.PathEncoding

open Std.Sat

abbrev Turn := ℕ → ℕ → ℕ → Bool
abbrev Triple := ℕ × ℕ × ℕ

def windows : List ℕ → List Triple
  | a :: b :: c :: rest => (a,b,c) :: windows (b :: c :: rest)
  | _ => []

def signedTurns (turn : Turn) (color : Bool) (points : List ℕ) : Prop :=
  ∀ t ∈ windows points, turn t.1 t.2.1 t.2.2 = color

def witnessSize (color : Bool) : ℕ := if color then 5 else 4
def witnessEnd (color : Bool) : ℕ := if color then 9 else 10

def witnessChoices (color : Bool) : List (List ℕ) :=
  (List.sublistsLen (witnessSize color) (List.range 9)).reverse

/-- A chain whose first point, last two points, and exact length are retained. -/
inductive Path (turn : Turn) (color : Bool) : ℕ → ℕ → ℕ → ℕ → Prop where
  | base {a i j} : a < i → i < j → turn a i j = color → Path turn color a i j 3
  | step {a i j b len} : Path turn color a i j len → j < b → turn i j b = color →
      Path turn color a j b (len + 1)

def packet (a b c d : ℕ) : List Triple := [(a,b,c), (a,b,d), (a,c,d), (b,c,d)]

def checkedTurn (turn : Turn) (t : Triple) : Bool := turn t.1 t.2.1 t.2.2

def pathLimit (color : Bool) : ℕ := if color then 6 else 5

/-- Exactly the abstract premises needed by the trimmed refutation. -/
structure Model (turn : Turn) : Prop where
  packet : ∀ a b c d i j k, a < b → b < c → c < d → d < 15 → i < j → j < k → k < 4 →
    ∀ color : Bool,
    checkedTurn turn ((PathEncoding.packet a b c d)[i]?.getD (0,0,0)) = color →
    checkedTurn turn ((PathEncoding.packet a b c d)[k]?.getD (0,0,0)) = color →
    checkedTurn turn ((PathEncoding.packet a b c d)[j]?.getD (0,0,0)) = color
  outgoing : ∀ a b c, 9 ≤ a → a < b → b < c → c < 15 → turn a b c = true
  preturn : ∀ a, a < 9 → turn a 9 10 = false
  outerTurn : ∀ a b, a < b → b ≤ 9 → turn a 10 11 = true → turn a b 14 = true
  maxLength : ∀ color a i j, j < 15 → ¬Path turn color a i j (pathLimit color + 1)
  cap5 : ∀ a i j, j ≤ 9 → ¬Path turn false a i j 5
  cup6 : ∀ a i j, (j < 9 ∨ (a < 9 ∧ j = 10)) → ¬Path turn true a i j 6
  witness : ∀ color, ∃ points ∈ witnessChoices color,
    signedTurns turn color (points ++ [witnessEnd color])

inductive Atom where
  | turn (a i j : ℕ)
  | path (color : Bool) (a i j len : ℕ)
  | span (color : Bool) (a j len : ℕ)
  | witness (color : Bool) (points : List ℕ)
  deriving BEq, DecidableEq

abbrev Lit := Atom × Bool

noncomputable def value (turn : Turn) (atom : Atom) : Bool := by
  classical
  exact match atom with
  | .turn a i j => turn a i j
  | .path color a i j len => decide (Path turn color a i j len)
  | .span color a j len => decide (∃ i, Path turn color a i j len)
  | .witness color points => decide (signedTurns turn color (points ++ [witnessEnd color]))

def falsePath (color : Bool) (a i j len : ℕ) : Lit :=
  if len = 3 then (.turn a i j, !color) else (.path color a i j len, false)

inductive Rule where
  | packet (a b c d i j k : ℕ) (color : Bool)
  | outgoing (a b c : ℕ)
  | preturn (a : ℕ)
  | outerTurn (a b : ℕ)
  | span (color : Bool) (a i j len : ℕ)
  | stop (color : Bool) (a i j len b : ℕ)
  | extend (color : Bool) (a i j len b : ℕ)
  | cap5 (a j : ℕ)
  | cup6 (a j : ℕ)
  | witnessTurn (color : Bool) (a b c : ℕ) (points : List ℕ)
  | witness (color : Bool)
  | invalid

def atomFor (p : Triple) : Atom := .turn p.1 p.2.1 p.2.2

def Rule.clause : Rule → List Lit
  | .packet a b c d i j k color =>
    let points := PathEncoding.packet a b c d
    [(atomFor (points[i]?.getD (0,0,0)), !color), (atomFor (points[j]?.getD (0,0,0)), color),
     (atomFor (points[k]?.getD (0,0,0)), !color)]
  | .outgoing a b c => [(.turn a b c, true)]
  | .preturn a => [(.turn a 9 10, false)]
  | .outerTurn a b => [(.turn a 10 11, false), (.turn a b 14, true)]
  | .span color a i j len => [falsePath color a i j len, (.span color a j len, true)]
  | .stop color a i j len b => [falsePath color a i j len, (.turn i j b, !color)]
  | .extend color a i j len b => [falsePath color a i j len, (.turn i j b, !color),
      (.path color a j b (len + 1), true)]
  | .cap5 a b => [(.span false a b 5, false)]
  | .cup6 a b => [(.span true a b 6, false)]
  | .witnessTurn color a b c points => [(.witness color points, false), (.turn a b c, color)]
  | .witness color => (witnessChoices color).map fun points => (.witness color points, true)
  | .invalid => []

def Rule.valid : Rule → Bool
  | .packet a b c d i j k _ => decide (a < b ∧ b < c ∧ c < d ∧ d < 15 ∧ i < j ∧ j < k ∧ k < 4)
  | .outgoing a b c => decide (9 ≤ a ∧ a < b ∧ b < c ∧ c < 15)
  | .preturn a => decide (a < 9)
  | .outerTurn a b => decide (a < b ∧ b ≤ 9)
  | .span _ a i j _ => decide (a < i ∧ i < j)
  | .stop color a i j len b => decide (a < i ∧ i < j ∧ j < b ∧ b < 15 ∧ len = pathLimit color)
  | .extend _ a i j len b => decide (a < i ∧ i < j ∧ j < b ∧ 3 ≤ len)
  | .cap5 _ j => decide (j ≤ 9)
  | .cup6 a j => decide (j < 9 ∨ (a < 9 ∧ j = 10))
  | .witnessTurn color a b c points => decide ((a,b,c) ∈ windows (points ++ [witnessEnd color]))
  | .witness _ => true
  | .invalid => false

theorem falsePath_true_or_path (turn : Turn) {color : Bool} {a i j len : ℕ}
    (ai : a < i) (ij : i < j) :
    let lit := falsePath color a i j len
    value turn lit.1 = lit.2 ∨ Path turn color a i j len := by
  classical
  by_cases base : len = 3
  · subst len
    change turn a i j = !color ∨ Path turn color a i j 3
    cases s : turn a i j <;> cases color <;> simp_all
    all_goals exact Path.base ai ij s
  · simp only [falsePath, if_neg base, value, decide_eq_false_iff_not]
    exact (em _).symm

theorem rule_sound {turn : Turn} (model : Model turn) (rule : Rule) (valid : rule.valid = true) :
    ∃ lit ∈ rule.clause, value turn lit.1 = lit.2 := by
  classical
  cases rule with
  | packet a b c d i j k color =>
    simp only [Rule.valid, decide_eq_true_eq] at valid
    obtain ⟨ab,bc,cd,dn,ij,jk,kn⟩ := valid
    let points := packet a b c d
    let x := points[i]?.getD (0,0,0)
    let y := points[j]?.getD (0,0,0)
    let z := points[k]?.getD (0,0,0)
    by_cases first : checkedTurn turn x = color
    · by_cases third : checkedTurn turn z = color
      · exact ⟨(atomFor y,color), by simp [Rule.clause,points,y],
          model.packet a b c d i j k ab bc cd dn ij jk kn color first third⟩
      · refine ⟨(atomFor z,!color), by simp [Rule.clause,points,z], ?_⟩
        change checkedTurn turn z = !color
        exact Bool.eq_not_of_ne third
    · refine ⟨(atomFor x,!color), by simp [Rule.clause,points,x], ?_⟩
      change checkedTurn turn x = !color
      exact Bool.eq_not_of_ne first
  | outgoing a b c =>
    simp only [Rule.valid, decide_eq_true_eq] at valid
    exact ⟨(.turn a b c,true), by simp [Rule.clause],
      model.outgoing a b c valid.1 valid.2.1 valid.2.2.1 valid.2.2.2⟩
  | preturn a =>
    exact ⟨(.turn a 9 10,false), by simp [Rule.clause], model.preturn a (by simpa [Rule.valid] using valid)⟩
  | outerTurn a b =>
    simp only [Rule.valid, decide_eq_true_eq] at valid
    cases col : turn a 10 11 with
    | false => exact ⟨(.turn a 10 11,false), by simp [Rule.clause], col⟩
    | true => exact ⟨(.turn a b 14,true), by simp [Rule.clause], model.outerTurn a b valid.1 valid.2 col⟩
  | span color a i j len =>
    simp only [Rule.valid, decide_eq_true_eq] at valid
    rcases falsePath_true_or_path turn (color := color) (len := len) valid.1 valid.2 with h | h
    · exact ⟨_, by simp [Rule.clause], h⟩
    · refine ⟨(.span color a j len,true), by simp [Rule.clause], ?_⟩
      simpa [value] using (show ∃ i, Path turn color a i j len from ⟨i,h⟩)
  | stop color a i j len b =>
    simp only [Rule.valid, decide_eq_true_eq] at valid
    obtain ⟨ai,ij,jb,bn,rfl⟩ := valid
    rcases falsePath_true_or_path turn (color := color) (len := pathLimit color) ai ij with h | h
    · exact ⟨_, by simp [Rule.clause], h⟩
    · refine ⟨(.turn i j b,!color), by simp [Rule.clause], ?_⟩
      change turn i j b = !color
      have avoid : turn i j b ≠ color := fun col => model.maxLength color a j b bn (.step h jb col)
      exact Bool.eq_not_of_ne avoid
  | extend color a i j len b =>
    simp only [Rule.valid, decide_eq_true_eq] at valid
    obtain ⟨ai,ij,jb,_⟩ := valid
    rcases falsePath_true_or_path turn (color := color) (len := len) ai ij with h | h
    · exact ⟨_, by simp [Rule.clause], h⟩
    · by_cases col : turn i j b = color
      · refine ⟨(.path color a j b (len+1),true), by simp [Rule.clause], ?_⟩
        simpa [value] using Path.step h jb col
      · refine ⟨(.turn i j b,!color), by simp [Rule.clause], ?_⟩
        change turn i j b = !color
        exact Bool.eq_not_of_ne col
  | cap5 a j =>
    refine ⟨(.span false a j 5,false), by simp [Rule.clause], ?_⟩
    simp only [value, decide_eq_false_iff_not]
    rintro ⟨i,p⟩
    exact model.cap5 a i j (by simpa [Rule.valid] using valid) p
  | cup6 a j =>
    refine ⟨(.span true a j 6,false), by simp [Rule.clause], ?_⟩
    simp only [value, decide_eq_false_iff_not]
    rintro ⟨i,p⟩
    exact model.cup6 a i j (by simpa [Rule.valid] using valid) p
  | witnessTurn color a b c points =>
    by_cases h : signedTurns turn color (points ++ [witnessEnd color])
    · exact ⟨(.turn a b c,color), by simp [Rule.clause],
        h (a,b,c) (by simpa [Rule.valid] using valid)⟩
    · exact ⟨(.witness color points,false), by simp [Rule.clause], by simp [value,h]⟩
  | witness color =>
    obtain ⟨points,mem,h⟩ := model.witness color
    exact ⟨(.witness color points,true), List.mem_map.mpr ⟨points,mem,rfl⟩, by simp [value,h]⟩
  | invalid => simp [Rule.valid] at valid

def decodeAtom : List ℕ → Atom
  | [0,a,b,c] => .turn a b c
  | [1,color,a,i,j,len] => .path (color == 1) a i j len
  | [2,color,a,j,len] => .span (color == 1) a j len
  | 3 :: color :: points => .witness (color == 1) points
  | _ => .turn 0 0 0

def decodeRule : List ℕ → Rule
  | [0,a,b,c,d,i,j,k,color] => .packet a b c d i j k (color == 1)
  | [1,a,b,c] => .outgoing a b c
  | [2,a] => .preturn a
  | [3,a,b] => .outerTurn a b
  | [4,color,a,i,j,len] => .span (color == 1) a i j len
  | [5,color,a,i,j,len,b] => .stop (color == 1) a i j len b
  | [6,color,a,i,j,len,b] => .extend (color == 1) a i j len b
  | [7,a,b] => .cap5 a b
  | [8,a,b] => .cup6 a b
  | 9 :: color :: a :: b :: c :: points => .witnessTurn (color == 1) a b c points
  | [10,color] => .witness (color == 1)
  | _ => .invalid

def symbols : Array Atom :=
  ((certificateRows (include_str "generated/exchange.variables")).map fun row =>
    decodeAtom (row.map Int.toNat)).toArray

def rules : List Rule :=
  (certificateRows (include_str "generated/exchange.rules")).map fun row => decodeRule (row.map Int.toNat)

def symbol (lit : Literal ℕ) : Lit := (symbols[lit.1]?.getD (.turn 0 0 0), lit.2)

private theorem rules_valid : rules.all Rule.valid = true := by native_decide

private theorem rules_exact : rules.map Rule.clause = exchangeCNF.clauses.toList.map (List.map symbol) := by
  native_decide

/-- Any interpretation of the chain predicates satisfying these geometric premises is impossible. -/
theorem impossible {turn : Turn} (model : Model turn) : False := by
  classical
  let assignment (i : ℕ) := value turn (symbols[i]?.getD (.turn 0 0 0))
  have sat : exchangeCNF.eval assignment = true := by
    rw [CNF.eval, ← Array.all_toList, List.all_eq_true]
    intro clause hclause
    have clause_mem : clause.map symbol ∈ rules.map Rule.clause := by
      rw [rules_exact]
      exact List.mem_map.mpr ⟨clause, hclause, rfl⟩
    obtain ⟨rule,inRules,sameClause⟩ : ∃ rule ∈ rules, rule.clause = clause.map symbol := by
      exact List.mem_map.mp clause_mem
    have valid := List.all_eq_true.mp rules_valid rule inRules
    obtain ⟨lit,member,truth⟩ := rule_sound model rule valid
    rw [sameClause] at member
    obtain ⟨raw,inClause,rfl⟩ := List.mem_map.mp member
    rw [CNF.Clause.eval, List.any_eq_true]
    exact ⟨raw, inClause, by simpa [symbol, assignment] using truth⟩
  rw [exchangeCNF_unsat assignment] at sat
  contradiction

#print axioms impossible

end ES79.PathEncoding
