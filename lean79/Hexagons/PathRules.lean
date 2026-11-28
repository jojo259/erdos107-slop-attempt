import Hexagons.ChainGeometry

/-! Sound clauses for the ordered-sign search for a convex hexagon. -/
namespace ES79.Hexagons

open ES8ActualRanks ES79.PathEncoding

def limit (atInfinity color : Bool) : Nat := if atInfinity && !color then 4 else 5

structure Avoidance (n : Nat) (atInfinity : Bool) (turn : Turn) : Prop where
  coherent : OrderedSigns n turn
  noHexagon : ¬ (colorConfig turn true).HasNGon 6 (Finset.range n)
  noRootedHexagon : atInfinity = true → ¬ (colorConfig turn true).HasNCap 5 (Finset.range n)

theorem Avoidance.no_long_path {n : Nat} {atInfinity : Bool} {turn : Turn}
    (avoid : Avoidance n atInfinity turn) {color : Bool} {a i j : Nat} (bound : j < n) :
    ¬ Path turn color a i j (limit atInfinity color + 1) := by
  intro path
  cases atInfinity <;> cases color
  · exact avoid.noHexagon (monochromatic_path_hexagon path bound)
  · exact avoid.noHexagon (monochromatic_path_hexagon path bound)
  · exact avoid.noRootedHexagon rfl (path_cap bound path)
  · exact avoid.noHexagon (monochromatic_path_hexagon path bound)

private theorem coherent_between : ∀ a b c d : Bool, coherent a b c d = true →
    ∀ i j k : Fin 4, i < j → j < k → ∀ color : Bool,
      (![a,b,c,d] : Fin 4 → Bool) i = color →
      (![a,b,c,d] : Fin 4 → Bool) k = color →
      (![a,b,c,d] : Fin 4 → Bool) j = color := by decide

private theorem sign_at_indices {n : Nat} {turn : Turn} (order : OrderedSigns n turn)
    {a b c d : Nat} (ab : a < b) (bc : b < c) (cd : c < d) (dn : d < n)
    {i j k : Nat} (ij : i < j) (jk : j < k) (kn : k < 4) {color : Bool} :
    checkedTurn turn ((packet a b c d)[i]?.getD (0,0,0)) = color →
    checkedTurn turn ((packet a b c d)[k]?.getD (0,0,0)) = color →
    checkedTurn turn ((packet a b c d)[j]?.getD (0,0,0)) = color := by
  let bits := ![turn a b c, turn a b d, turn a c d, turn b c d]
  have get (r : Fin 4) : checkedTurn turn ((packet a b c d)[r.val]?.getD (0,0,0)) = bits r := by
    fin_cases r <;> rfl
  rw [get ⟨i,by omega⟩, get ⟨k,kn⟩, get ⟨j,by omega⟩]
  exact coherent_between _ _ _ _ (order a b c d ab bc cd dn) _ _ _ ij jk color

inductive PathRule where
  | packet (a b c d i j k : Nat) (color : Bool)
  | span (color : Bool) (a i j len : Nat)
  | stop (color : Bool) (a i j len b : Nat)
  | extend (color : Bool) (a i j len b : Nat)
  | join (a b cup cap : Nat)
  | invalid

def PathRule.clause : PathRule → List Lit
  | .packet a b c d i j k color => (Rule.packet a b c d i j k color).clause
  | .span color a i j len => (Rule.span color a i j len).clause
  | .stop color a i j len b => (Rule.stop color a i j len b).clause
  | .extend color a i j len b => (Rule.extend color a i j len b).clause
  | .join a b cup cap => [(.span true a b cup,false),(.span false a b cap,false)]
  | .invalid => []

def PathRule.valid (n : Nat) (atInfinity : Bool) : PathRule → Bool
  | .packet a b c d i j k _ => decide (a < b ∧ b < c ∧ c < d ∧ d < n ∧ i < j ∧ j < k ∧ k < 4)
  | .span _ a i j len => decide (a < i ∧ i < j ∧ 3 ≤ len)
  | .stop color a i j len b => decide (a < i ∧ i < j ∧ j < b ∧ b < n ∧ len = limit atInfinity color)
  | .extend _ a i j len b => decide (a < i ∧ i < j ∧ j < b ∧ 3 ≤ len)
  | .join a b cup cap => decide (a < b ∧ b < n ∧ cup + cap = 8)
  | .invalid => false

theorem PathRule.sound {n : Nat} {atInfinity : Bool} {turn : Turn}
    (avoid : Avoidance n atInfinity turn) (rule : PathRule) (valid : rule.valid n atInfinity = true) :
    ∃ lit ∈ rule.clause, value turn lit.1 = lit.2 := by
  classical
  cases rule with
  | packet a b c d i j k color =>
    simp only [PathRule.valid, decide_eq_true_eq] at valid
    obtain ⟨ab,bc,cd,dn,ij,jk,kn⟩ := valid
    let x := (PathEncoding.packet a b c d)[i]?.getD (0,0,0)
    let y := (PathEncoding.packet a b c d)[j]?.getD (0,0,0)
    let z := (PathEncoding.packet a b c d)[k]?.getD (0,0,0)
    by_cases first : checkedTurn turn x = color
    · by_cases third : checkedTurn turn z = color
      · exact ⟨(atomFor y,color), by simp [PathRule.clause,Rule.clause,y],
          sign_at_indices avoid.coherent ab bc cd dn ij jk kn first third⟩
      · exact ⟨(atomFor z,!color),by simp [PathRule.clause,Rule.clause,z],Bool.eq_not_of_ne third⟩
    · exact ⟨(atomFor x,!color),by simp [PathRule.clause,Rule.clause,x],Bool.eq_not_of_ne first⟩
  | span color a i j len =>
    simp only [PathRule.valid, decide_eq_true_eq] at valid
    rcases falsePath_true_or_path turn (color := color) (len := len) valid.1 valid.2.1 with h | h
    · exact ⟨_,by simp [PathRule.clause,Rule.clause],h⟩
    · exact ⟨(.span color a j len,true),by simp [PathRule.clause,Rule.clause],
        by simpa [value] using (show ∃ i, Path turn color a i j len from ⟨i,h⟩)⟩
  | stop color a i j len b =>
    simp only [PathRule.valid, decide_eq_true_eq] at valid
    obtain ⟨ai,ij,jb,bn,rfl⟩ := valid
    rcases falsePath_true_or_path turn (color := color) (len := limit atInfinity color) ai ij with h | h
    · exact ⟨_,by simp [PathRule.clause,Rule.clause],h⟩
    · have disagree : turn i j b ≠ color := fun same => avoid.no_long_path bn (.step h jb same)
      exact ⟨(.turn i j b,!color),by simp [PathRule.clause,Rule.clause],Bool.eq_not_of_ne disagree⟩
  | extend color a i j len b =>
    simp only [PathRule.valid, decide_eq_true_eq] at valid
    obtain ⟨ai,ij,jb,_⟩ := valid
    rcases falsePath_true_or_path turn (color := color) (len := len) ai ij with h | h
    · exact ⟨_,by simp [PathRule.clause,Rule.clause],h⟩
    · by_cases col : turn i j b = color
      · have path := Path.step h jb col
        exact ⟨(.path color a j b (len+1),true),by simp [PathRule.clause,Rule.clause],by simp [value,path]⟩
      · exact ⟨(.turn i j b,!color),by simp [PathRule.clause,Rule.clause],Bool.eq_not_of_ne col⟩
  | join a b cup cap =>
    simp only [PathRule.valid, decide_eq_true_eq] at valid
    by_cases hasCup : ∃ i, Path turn true a i b cup
    · obtain ⟨i,cupPath⟩ := hasCup
      have noCap : ¬ ∃ j, Path turn false a j b cap := by
        rintro ⟨j,capPath⟩
        exact avoid.noHexagon (joined_paths_hexagon cupPath capPath valid.2.2 valid.2.1)
      exact ⟨(.span false a b cap,false),by simp [PathRule.clause],by simp [value,noCap]⟩
    · exact ⟨(.span true a b cup,false),by simp [PathRule.clause],by simp [value,hasCup]⟩
  | invalid => simp [PathRule.valid] at valid

def decodePathRule : List Nat → PathRule
  | [0,a,b,c,d,i,j,k,color] => .packet a b c d i j k (color == 1)
  | [1,color,a,i,j,len] => .span (color == 1) a i j len
  | [2,color,a,i,j,len,b] => .stop (color == 1) a i j len b
  | [3,color,a,i,j,len,b] => .extend (color == 1) a i j len b
  | [4,a,b,cup,cap] => .join a b cup cap
  | _ => .invalid

open Std.Sat

theorem no_avoidance_of_refutation {n : Nat} {atInfinity : Bool} {turn : Turn}
    (symbols : Nat → Atom) (rules : List PathRule) (cnf : CNF Nat)
    (premises : cnf.clauses.toList.map (fun row => row.map (fun lit => (symbols lit.1, lit.2))) =
      rules.map PathRule.clause)
    (checked : rules.all (PathRule.valid n atInfinity) = true) (unsatisfiable : cnf.Unsat) :
    ¬ Avoidance n atInfinity turn := by
  intro avoid
  classical
  let assignment (i : Nat) : Bool := value turn (symbols i)
  have satisfied : cnf.eval assignment = true := by
    rw [CNF.eval, ← Array.all_toList, List.all_eq_true]
    intro clause inCNF
    let symbolic := fun lit : Nat × Bool => (symbols lit.1, lit.2)
    have member : clause.map symbolic ∈ rules.map PathRule.clause := by
      rw [← premises]
      exact List.mem_map.mpr ⟨clause,inCNF,rfl⟩
    obtain ⟨rule,inRules,same⟩ := List.mem_map.mp member
    obtain ⟨one,inClause,signed⟩ := PathRule.sound avoid rule (List.all_eq_true.mp checked rule inRules)
    rw [same] at inClause
    obtain ⟨original,originalMem,rfl⟩ := List.mem_map.mp inClause
    rw [CNF.Clause.eval, List.any_eq_true]
    exact ⟨original,originalMem,by simpa [assignment,symbolic] using signed⟩
  rw [unsatisfiable assignment] at satisfied
  contradiction

end ES79.Hexagons
