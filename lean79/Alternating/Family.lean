import Alternating.Normalize
import Alternating.LocalGeometry

/-! Turning an arbitrary family of nine alternating triangles into the
three-round coordinates of the finite proof. -/
namespace ES79.Alternating

open ES8Geometry

def familyPoints {n : Nat} (p : Fin n → Triangle) : Set Point :=
  Set.range (Function.uncurry p)

def TriangleGeneral {n : Nat} (p : Fin n → Triangle) : Prop :=
  Function.Injective (Function.uncurry p) ∧
    ∀ a b c : Fin n × Fin 3, a ≠ b → a ≠ c → b ≠ c →
      orient (p a.1 a.2) (p b.1 b.2) (p c.1 c.2) ≠ 0

private def flatten (p : Fin 9 → Triangle) (i : Nat) : Point :=
  p ⟨i % 9, by omega⟩ ⟨i / 9 % 3, by omega⟩

private theorem flattened_label (p : Fin 9 → Triangle) (color : Fin 9) (row : Fin 3) :
    flatten p (color.val + 9*row.val) = p color row := by
  have a := color.isLt
  have b := row.isLt
  unfold flatten
  congr 1 <;> apply Fin.ext <;> dsimp <;> omega

private theorem pair_word_flattened {p : Fin 9 → Triangle} {i j : Fin 9}
    (precedes : Precedes (p i) (p j)) :
    CyclicOn (flatten p) (pairWord 9 i.val j.val) := by
  apply cyclic_on_of_ccw_six rfl _ precedes
  intro k
  fin_cases k
  · exact flattened_label p i 0
  · exact flattened_label p j 0
  · exact flattened_label p i 1
  · exact flattened_label p j 1
  · exact flattened_label p i 2
  · exact flattened_label p j 2

private theorem covered_pair_word :
    ∀ a b c : Fin 27, a < b → b < c → (colorsOf 9 [a.val,b.val,c.val]).length ≠ 3 →
      ∃ i j : Fin 9, i < j ∧ [a.val,b.val,c.val] ∈ choices 3 (pairWord 9 i.val j.val) := by
  native_decide

private theorem positive_in_subword {p : Nat → Point} {word : List Nat} (cyc : CyclicOn p word)
    {a b c : Nat} (sub : [a,b,c] ∈ choices 3 word) : 0 < orient (p a) (p b) (p c) := by
  obtain ⟨e,matching⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp (mem_choices.mp sub).1
  have first : a = word[(e 0).val]?.getD 0 := by
    rw [List.getElem?_eq_getElem (e 0).isLt]
    exact matching 0
  have second : b = word[(e 1).val]?.getD 0 := by
    rw [List.getElem?_eq_getElem (e 1).isLt]
    exact matching 1
  have third : c = word[(e 2).val]?.getD 0 := by
    rw [List.getElem?_eq_getElem (e 2).isLt]
    exact matching 2
  rw [first,second,third]
  exact positive_of_positions cyc (e.strictMono (by decide : (0 : Fin 3) < 1))
    (e.strictMono (by decide : (1 : Fin 3) < 2)) (e 2).isLt

private theorem two_color_flattened {p : Fin 9 → Triangle}
    (ordered : ∀ i j, i < j → Precedes (p i) (p j)) : TwoColorPositive (flatten p) 9 := by
  intro a b c ab bc hc two
  obtain ⟨i,j,ij,sub⟩ := covered_pair_word ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,hc⟩ ab bc two
  exact positive_in_subword (pair_word_flattened (ordered i j ij)) sub

private theorem extreme_vertex (p : Fin 9 → Triangle) (inj : Function.Injective (Function.uncurry p)) :
    ∃ i j, p i j ∉ convexHull ℝ (familyPoints p \ {p i j}) := by
  obtain ⟨t,separated⟩ := ES8Final.exists_separating_shear (Function.uncurry p) inj
  let value := fun i : Fin 9 × Fin 3 => (ES8Final.shear t (p i.1 i.2)).1
  obtain ⟨root, _, maximal⟩ := Finset.exists_max_image Finset.univ value Finset.univ_nonempty
  refine ⟨root.1, root.2, exposed_not_in_hull _ _ (-1) (-t) (value root) ?_ ?_⟩
  · unfold value ES8Final.shear affine
    dsimp
    ring
  · rintro x ⟨⟨position,rfl⟩,different⟩
    have notRoot : position ≠ root := by
      rintro rfl
      exact different rfl
    have lt : value position < value root := lt_of_le_of_ne (maximal position (by simp))
      (fun equal => notRoot (separated equal))
    change (p position.1 position.2).1 + t * (p position.1 position.2).2 <
      (p root.1 root.2).1 + t * (p root.1 root.2).2 at lt
    change 0 < (-1) * (p position.1 position.2).1 + (-t) * (p position.1 position.2).2 +
      ((p root.1 root.2).1 + t * (p root.1 root.2).2)
    linarith only [lt]

theorem family_normalized (p : Fin 9 → Triangle) (general : TriangleGeneral p)
    (alternating : ∀ i j, i ≠ j → Alternates (p i) (p j)) :
    ∃ q : Nat → Point, GeneralOn q 27 ∧ TwoColorPositive q 9 ∧
      (q '' {i | i < 27}) ⊆ familyPoints p ∧
      ∃ root < 27, root % 9 = 0 ∧ q root ∉ convexHull ℝ (familyPoints p \ {q root}) := by
  obtain ⟨ref,row,extreme⟩ := extreme_vertex p general.1
  obtain ⟨number, shift, bijective, first, noShift, ordered⟩ :=
    exists_cyclic_numbering p ref alternating
  let position (i : Nat) : Fin 9 × Fin 3 :=
    let color := number ⟨i % 9, by omega⟩
    (color, ⟨i / 9 % 3, by omega⟩ + shift color)
  let numbered (i : Fin 9) := shiftTriangle (p (number i)) (shift (number i))
  let q := flatten numbered
  have at_pos (i : Nat) : q i = p (position i).1 (position i).2 := rfl
  have position_inj : Set.InjOn position {i | i < 27} := by
    intro a ha b hb equal
    have boundsA : a < 27 := ha
    have boundsB : b < 27 := hb
    have col := congrArg Prod.fst equal
    change number ⟨a % 9, _⟩ = number ⟨b % 9, _⟩ at col
    have residue := congrArg Fin.val (bijective.1 col)
    have rwRow := congrArg Prod.snd equal
    change (⟨a / 9 % 3, _⟩ : Fin 3) + shift (number ⟨a % 9, _⟩) =
      (⟨b / 9 % 3, _⟩ : Fin 3) + shift (number ⟨b % 9, _⟩) at rwRow
    rw [col] at rwRow
    have row_eq := congrArg Fin.val (add_right_cancel rwRow)
    dsimp at residue row_eq
    omega
  refine ⟨q, ⟨?_,?_⟩, two_color_flattened ordered, ?_, ?_⟩
  · intro i hi j hj eq
    exact position_inj hi hj (general.1 (by simpa only [Function.uncurry, ← at_pos] using eq))
  · intro a b c ha hb hc ab ac bc
    exact general.2 (position a) (position b) (position c)
      (fun eq => ab (position_inj ha hb eq)) (fun eq => ac (position_inj ha hc eq))
      (fun eq => bc (position_inj hb hc eq))
  · rintro x ⟨i,_,rfl⟩
    exact ⟨position i, rfl⟩
  · refine ⟨9*row.val, by have := row.isLt; omega, by omega, ?_⟩
    have selected : q (9*row.val) = p ref row := by
      have identify := flattened_label numbered 0 row
      change q (0 + 9*row.val) = p (number 0) (row + shift (number 0)) at identify
      simpa [first, noShift] using identify
    rwa [selected]

end ES79.Alternating
