import Alternating.Census

/-! An exhaustive search for the three sign tables on three colours that survive the
heptagon-avoidance filter. -/
namespace ES79.Alternating

def rainbowTriples : List (List Nat) :=
  (choices 3 (List.range 9)).filter fun t => (colorsOf 3 t).length == 3

/-- A signed factor in a determinant identity. The missing index denotes a
two-colour triple, whose sign is already fixed. -/
structure LocalFactor where
  index : Option Nat
  flipped : Bool

def localFactor (a b c : Nat) (flipped : Bool := false) : LocalFactor :=
  let i := rainbowTriples.idxOf (sortLabels [a,b,c])
  ⟨if i < rainbowTriples.length then some i else none, inversionParity a b c ^^ flipped⟩

def LocalFactor.eval (factor : LocalFactor) (flags : List Bool) : Option Bool :=
  match factor.index with
  | none => some factor.flipped
  | some i => flags[i]?.map (· ^^ factor.flipped)

abbrev LocalRule := List (List LocalFactor)

def evalTerm (flags : List Bool) : List LocalFactor → Option Bool
  | [] => some false
  | factor :: rest => do
    let first ← factor.eval flags
    let tail ← evalTerm flags rest
    return first ^^ tail

def violated (flags : List Bool) (rule : LocalRule) : Bool :=
  rule.all (fun t => evalTerm flags t == some false) ||
  rule.all (fun t => evalTerm flags t == some true)

def affineRule (a b c d : Nat) : LocalRule :=
  [[localFactor a b c], [localFactor a b d true],
   [localFactor a c d], [localFactor b c d true]]

def pluckerRule (p a b c d : Nat) : LocalRule :=
  [[localFactor p a b, localFactor p c d],
   [localFactor p a c true, localFactor p b d],
   [localFactor p a d, localFactor p b c]]

def localRules : List LocalRule :=
  ((choices 4 (List.range 9)).filterMap fun
    | [a,b,c,d] => some (affineRule a b c d)
    | _ => none) ++
  ((choices 5 (List.range 9)).flatMap fun five =>
    five.filterMap fun p =>
      match five.erase p with
      | [a,b,c,d] => some (pluckerRule p a b c d)
      | _ => none)

def ruleLength (rule : LocalRule) : Nat :=
  rule.flatten.foldl (fun required factor =>
    max required ((factor.index.map (· + 1)).getD 0)) 0

private def levels : List (List LocalRule) :=
  (List.range' 1 rainbowTriples.length).map fun size =>
    localRules.filter fun r => ruleLength r == size

private def expand (rules : List LocalRule) (prefixes : List (List Bool)) : List (List Bool) :=
  prefixes.flatMap fun trail =>
    ([trail ++ [false], trail ++ [true]]).filter fun q =>
      rules.all fun rule => !(violated q rule)

def localTables : List (List Bool) := levels.foldl (fun ps rs => expand rs ps) [[]]

def flagNegative (flags : List Bool) (triple : List Nat) : Bool :=
  flags[rainbowTriples.idxOf triple]?.getD false

def flagEvenQuad (flags : List Bool) (quad : List Nat) : Bool :=
  !(choices 3 quad |>.foldl (fun odd triple => odd ^^ flagNegative flags triple) false)

def flagEvenSeven (flags : List Bool) (seven : List Nat) : Bool :=
  (choices 4 seven).all (flagEvenQuad flags)

def localSurvivors : List (List Bool) := localTables.filter fun flags =>
  !(choices 7 (List.range 9) |>.any (flagEvenSeven flags))

def templateFlags (middle : Nat) : List Bool :=
  rainbowTriples.map (negativeTurn 3 (fun _ => middle))

private def auditLocal : Bool :=
  rainbowTriples.length == 27 && localTables.length == 76 &&
    (localSurvivors.mergeSort (· ≤ ·) == ([0,1,2].map templateFlags).mergeSort (· ≤ ·))

private theorem audit_local : auditLocal = true := by native_decide

private theorem evalFactor_append {factor : LocalFactor} {flags tail : List Bool} {b : Bool}
    (known : factor.eval flags = some b) : factor.eval (flags ++ tail) = some b := by
  cases factor with
  | mk index flipped =>
    cases index with
    | none => exact known
    | some i =>
      unfold LocalFactor.eval at known ⊢
      have bound : i < flags.length := by
        by_contra! outside
        simp [List.getElem?_eq_none_iff.mpr outside] at known
      simpa only [List.getElem?_append_left bound] using known

private theorem evalTerm_append {term : List LocalFactor} {flags tail : List Bool} {b : Bool}
    (known : evalTerm flags term = some b) : evalTerm (flags ++ tail) term = some b := by
  induction term generalizing b with
  | nil => exact known
  | cons factor rest ih =>
    cases head : factor.eval flags with
    | none => simp [evalTerm, head] at known
    | some u =>
      cases next : evalTerm flags rest with
      | none => simp [evalTerm, head, next] at known
      | some v =>
        have head' := evalFactor_append (tail := tail) head
        have next' := ih next
        simpa [evalTerm, head, next, head', next'] using known

private theorem violation_append {rule : LocalRule} {flags tail : List Bool}
    (bad : violated flags rule = true) : violated (flags ++ tail) rule = true := by
  simp only [violated, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at bad ⊢
  rcases bad with bad | bad
  · exact Or.inl fun t mem => evalTerm_append (bad t mem)
  · exact Or.inr fun t mem => evalTerm_append (bad t mem)

private theorem in_search {layers : List (List LocalRule)} {prefixes : List (List Bool)}
    {trail suffix : List Bool} (present : trail ∈ prefixes) (lengths : suffix.length = layers.length)
    (good : ∀ rules ∈ layers, ∀ rule ∈ rules, violated (trail ++ suffix) rule = false) :
    trail ++ suffix ∈ layers.foldl (fun ps rs => expand rs ps) prefixes := by
  induction layers generalizing prefixes trail suffix with
  | nil =>
    have empty : suffix = [] := List.length_eq_zero_iff.mp lengths
    simpa [empty] using present
  | cons rules more ih =>
    cases suffix with
    | nil => simp at lengths
    | cons b rest =>
      let extended := trail ++ [b]
      have within : extended ∈ expand rules prefixes := by
        apply List.mem_flatMap.mpr
        refine ⟨trail, present, List.mem_filter.mpr ⟨?_, ?_⟩⟩
        · cases b <;> simp [extended]
        · refine List.all_eq_true.mpr (fun rule mem => ?_)
          cases bad : violated extended rule with
          | false => rfl
          | true =>
            have violation : violated (extended ++ rest) rule = true := violation_append bad
            have accepted := good rules (by simp) rule mem
            rw [show extended ++ rest = trail ++ b :: rest by simp [extended]] at violation
            simp [accepted] at violation
      have next := ih within (by simpa using lengths) (by
        intro rs hrs r hr
        simpa [extended, List.append_assoc] using good rs (by simp [hrs]) r hr)
      simpa [extended, List.append_assoc] using next

theorem classified_local_flags (flags : List Bool) (length : flags.length = rainbowTriples.length)
    (identities : ∀ rule ∈ localRules, violated flags rule = false)
    (avoids : ∀ seven ∈ choices 7 (List.range 9), flagEvenSeven flags seven = false) :
    ∃ middle < 3, flags = templateFlags middle := by
  have tables : flags ∈ localTables := by
    have covered := in_search (layers := levels) (trail := []) (suffix := flags)
      (prefixes := [[]]) (by simp) (by simpa [levels] using length) (by
        intro rs hr r mem
        rcases List.mem_map.mp hr with ⟨size, _, rfl⟩
        simpa using identities r (List.mem_filter.mp mem).1)
    simpa [localTables] using covered
  have survivor : flags ∈ localSurvivors := by
    apply List.mem_filter.mpr
    exact ⟨tables, by simpa [List.any_eq_false] using avoids⟩
  have exact_sort : localSurvivors.mergeSort (· ≤ ·) =
      ([0,1,2].map templateFlags).mergeSort (· ≤ ·) := by
    have h : (rainbowTriples.length == 27) = true ∧ (localTables.length == 76) = true ∧
        (localSurvivors.mergeSort (· ≤ ·) == ([0,1,2].map templateFlags).mergeSort (· ≤ ·)) =
          true := by
      simpa only [auditLocal, Bool.and_eq_true, and_assoc] using audit_local
    exact beq_iff_eq.mp h.2.2
  have listed : flags ∈ ([0,1,2].map templateFlags) := by
    rw [← List.mem_mergeSort, ← exact_sort, List.mem_mergeSort]
    exact survivor
  obtain ⟨middle, mem, same⟩ := List.mem_map.mp listed
  have bound : middle < 3 := by simp at mem; omega
  exact ⟨middle, bound, same.symm⟩

end ES79.Alternating
