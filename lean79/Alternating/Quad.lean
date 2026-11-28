import Alternating.Determinants
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! The planar four-set criterion used in the finite enumerations. -/
namespace ES79.Alternating

open ES8Geometry

def quadProduct (a b c d : Point) : ℝ :=
  orient a b c * orient a b d * orient a c d * orient b c d

theorem quad_swap_first (a b c d : Point) :
    quadProduct b a c d = quadProduct a b c d := by
  unfold quadProduct
  rw [orient_swap_first a b c, orient_swap_first a b d]
  ring

theorem quad_swap_middle (a b c d : Point) :
    quadProduct a c b d = quadProduct a b c d := by
  unfold quadProduct
  rw [orient_swap_last a b c, orient_swap_first b c d]
  ring

theorem quad_swap_last (a b c d : Point) :
    quadProduct a b d c = quadProduct a b c d := by
  unfold quadProduct
  rw [orient_swap_last a c d, orient_swap_last b c d]
  ring

/-- Inside a counterclockwise triangle, all three directed edge signs are
strictly positive when the edge determinants are nonzero. -/
private theorem inside_ccw (a b c d : Point) (abc : 0 < orient a b c)
    (abd : orient a b d ≠ 0) (acd : orient a c d ≠ 0) (bcd : orient b c d ≠ 0)
    (inside : d ∈ convexHull ℝ ({a,b,c} : Set Point)) :
    0 < orient a b d ∧ orient a c d < 0 ∧ 0 < orient b c d := by
  have cab : orient c a b = orient a b c := orient_rotate c a b
  have bca : orient b c a = orient a b c := (orient_rotate a b c).symm
  have insideB : d ∈ convexHull ℝ ({b,c,a} : Set Point) := by
    convert inside using 2
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have insideC : d ∈ convexHull ℝ ({c,a,b} : Set Point) := by
    convert inside using 2
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have sideAB := edge_sign_of_mem_triangle a b c d abc.le inside
  have sideBC := edge_sign_of_mem_triangle b c a d (by rw [bca]; exact abc.le) insideB
  have sideCA := edge_sign_of_mem_triangle c a b d (by rw [cab]; exact abc.le) insideC
  rw [orient_swap_first a c d, neg_nonneg] at sideCA
  exact ⟨sideAB.lt_of_ne abd.symm, sideCA.lt_of_ne acd, sideBC.lt_of_ne bcd.symm⟩

theorem negative_quad_of_inside (a b c d : Point)
    (abc : orient a b c ≠ 0) (abd : orient a b d ≠ 0)
    (acd : orient a c d ≠ 0) (bcd : orient b c d ≠ 0)
    (inside : d ∈ convexHull ℝ ({a,b,c} : Set Point)) : quadProduct a b c d < 0 := by
  have ccw : ∀ a b c d : Point, 0 < orient a b c → orient a b d ≠ 0 →
      orient a c d ≠ 0 → orient b c d ≠ 0 →
      d ∈ convexHull ℝ ({a,b,c} : Set Point) → quadProduct a b c d < 0 := by
    intro a b c d abc abd acd bcd inside
    obtain ⟨ab, ac, bc⟩ := inside_ccw a b c d abc abd acd bcd inside
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos abc ab) ac) bc
  rcases lt_or_gt_of_ne abc with neg | pos
  · rw [← quad_swap_first a b c d]
    apply ccw
    · rwa [orient_swap_first, neg_pos]
    · rwa [orient_swap_first, neg_ne_zero]
    · exact bcd
    · exact acd
    · simpa only [Set.insert_comm] using inside
  · exact ccw a b c d pos abd acd bcd inside

/-- A strict interior point of one of the four triangles gives a negative
product. Conversely, a negative product has exactly one negative sign
after possibly reversing all four signs and identifies an interior point. -/
theorem inside_of_negative_quad (a b c d : Point) (negative : quadProduct a b c d < 0) :
    a ∈ convexHull ℝ ({b,c,d} : Set Point) ∨ b ∈ convexHull ℝ ({a,c,d} : Set Point) ∨
    c ∈ convexHull ℝ ({a,b,d} : Set Point) ∨ d ∈ convexHull ℝ ({a,b,c} : Set Point) := by
  have inside (x y z p : Point)
      (h₁ : 0 < orient x y z * orient x y p)
      (h₂ : 0 < orient x y z * orient y z p)
      (h₃ : 0 < orient x y z * -orient x z p) : p ∈ convexHull ℝ ({x,y,z} : Set Point) := by
    rcases mul_pos_iff.mp h₁ with ⟨orientation, ab⟩ | ⟨orientation, ab⟩
    · have bc := pos_of_mul_pos_right h₂ orientation.le
      have ca := pos_of_mul_pos_right h₃ orientation.le
      exact mem_triangle_of_edge_signs x y z p orientation ab.le bc.le
        (by rw [orient_swap_first]; exact ca.le)
    · have bc := neg_of_mul_pos_right h₂ orientation.le
      have ca := neg_of_mul_pos_right h₃ orientation.le
      have member : p ∈ convexHull ℝ ({y,x,z} : Set Point) := by
        apply mem_triangle_of_edge_signs
        · rwa [orient_swap_first, neg_pos]
        · rw [orient_swap_first]; exact (neg_pos.mpr ab).le
        · exact (neg_lt_zero.mp ca).le
        · rw [orient_swap_first]; exact (neg_pos.mpr bc).le
      simpa only [Set.insert_comm] using member
  have abc : orient b c a = orient a b c := (orient_rotate a b c).symm
  have abd : orient d a b = orient a b d := orient_rotate d a b
  have acd : orient c d a = orient a c d := (orient_rotate a c d).symm
  have bcd : orient c d b = orient b c d := (orient_rotate b c d).symm
  have forA (h₁ : 0 < orient b c d * orient a b c)
      (h₂ : 0 < orient b c d * orient a c d)
      (h₃ : 0 < orient b c d * -orient a b d) :
      a ∈ convexHull ℝ ({b,c,d} : Set Point) := by
    apply inside
    · rwa [abc]
    · rwa [acd]
    · rwa [orient_rotate b d a, abd]
  have forB (h₁ : 0 < orient a c d * -orient a b c)
      (h₂ : 0 < orient a c d * orient b c d)
      (h₃ : 0 < orient a c d * orient a b d) :
      b ∈ convexHull ℝ ({a,c,d} : Set Point) := by
    apply inside
    · rwa [orient_swap_last a b c]
    · rwa [bcd]
    · rw [orient_swap_last a b d, neg_neg]; exact h₃
  have forC (h₁ : 0 < orient a b d * orient a b c)
      (h₂ : 0 < orient a b d * -orient b c d)
      (h₃ : 0 < orient a b d * orient a c d) :
      c ∈ convexHull ℝ ({a,b,d} : Set Point) := by
    apply inside
    · exact h₁
    · rwa [orient_swap_last b c d]
    · rw [orient_swap_last a c d, neg_neg]; exact h₃
  have forD (h₁ : 0 < orient a b c * orient a b d)
      (h₂ : 0 < orient a b c * orient b c d)
      (h₃ : 0 < orient a b c * -orient a c d) :
      d ∈ convexHull ℝ ({a,b,c} : Set Point) := inside a b c d h₁ h₂ h₃
  simp only [quadProduct, mul_neg_iff, mul_pos_iff] at negative
  rcases negative with ⟨firstThree, hd⟩ | ⟨firstThree, hd⟩
  all_goals rcases firstThree with ⟨firstTwo, hc⟩ | ⟨firstTwo, hc⟩
  all_goals rcases firstTwo with ⟨ha, hb⟩ | ⟨ha, hb⟩
  all_goals first
    | (apply Or.inl; apply forA) <;>
        (simp only [mul_pos_iff, neg_pos, neg_lt_zero];
          first | exact Or.inl ⟨‹_›, ‹_›⟩ | exact Or.inr ⟨‹_›, ‹_›⟩)
    | (apply Or.inr; apply Or.inl; apply forB) <;>
        (simp only [mul_pos_iff, neg_pos, neg_lt_zero];
          first | exact Or.inl ⟨‹_›, ‹_›⟩ | exact Or.inr ⟨‹_›, ‹_›⟩)
    | (apply Or.inr; apply Or.inr; apply Or.inl; apply forC) <;>
        (simp only [mul_pos_iff, neg_pos, neg_lt_zero];
          first | exact Or.inl ⟨‹_›, ‹_›⟩ | exact Or.inr ⟨‹_›, ‹_›⟩)
    | (apply Or.inr; apply Or.inr; apply Or.inr; apply forD) <;>
        (simp only [mul_pos_iff, neg_pos, neg_lt_zero];
          first | exact Or.inl ⟨‹_›, ‹_›⟩ | exact Or.inr ⟨‹_›, ‹_›⟩)

/-- Carathéodory reduces a nonextreme point of a planar set to a triangle. -/
theorem convex_position_of_positive_quads (S : Finset Point) (size : 4 ≤ S.card)
    (general : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a ≠ b → a ≠ c → b ≠ c → orient a b c ≠ 0)
    (positive : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      0 < quadProduct a b c d) :
    ConvexPosition (↑S : Set Point) := by
  classical
  intro d hd inside
  have hdS : d ∈ S := hd
  rw [← Finset.coe_erase] at inside
  let small := Caratheodory.minCardFinsetOfMemConvexHull inside
  have sub : small ⊆ S.erase d := Caratheodory.minCardFinsetOfMemConvexHull_subseteq inside
  have dimension : Module.finrank ℝ Point = 2 := by
    simp [Point, Module.finrank_prod]
  have atMost : small.card ≤ 3 := by
    have bound := (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull inside).card_le_finrank_succ
    have below := Submodule.finrank_le
      (vectorSpan ℝ (Set.range ((↑) : small → Point)))
    rw [dimension] at below
    simpa [small] using bound.trans (Nat.add_le_add_right below 1)
  have enough : 3 ≤ (S.erase d).card := by
    rw [Finset.card_erase_of_mem hdS]
    omega
  obtain ⟨triangle, larger, inErase, card⟩ := Finset.exists_subsuperset_card_eq sub atMost enough
  obtain ⟨a,b,c,ab,ac,bc, rfl⟩ := Finset.card_eq_three.mp card
  have ha : a ∈ S.erase d := inErase (by simp)
  have hb : b ∈ S.erase d := inErase (by simp)
  have hc : c ∈ S.erase d := inErase (by simp)
  obtain ⟨ad,ha⟩ := Finset.mem_erase.mp ha
  obtain ⟨bd,hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨cd,hc⟩ := Finset.mem_erase.mp hc
  have inTriangle : d ∈ convexHull ℝ ({a,b,c} : Set Point) := by
    simpa using convexHull_mono (Finset.coe_subset.mpr larger)
      (Caratheodory.mem_minCardFinsetOfMemConvexHull inside)
  have neg := negative_quad_of_inside a b c d
    (general a ha b hb c hc ab ac bc) (general a ha b hb d hdS ab ad bd)
    (general a ha c hc d hdS ac ad cd) (general b hb c hc d hdS bc bd cd) inTriangle
  exact (not_lt_of_ge (positive a ha b hb c hc d hdS ab ac ad bc bd cd).le) neg

theorem not_convex_position_of_negative_quad (S : Set Point) {a b c d : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (negative : quadProduct a b c d < 0) : ¬ ConvexPosition S := by
  intro convex
  rcases inside_of_negative_quad a b c d negative with inside | inside | inside | inside
  · apply convex a ha (convexHull_mono ?_ inside)
    simp [Set.insert_subset_iff, hb, hc, hd, Ne.symm ab, Ne.symm ac, Ne.symm ad]
  · apply convex b hb (convexHull_mono ?_ inside)
    simp [Set.insert_subset_iff, ha, hc, hd, ab, Ne.symm bc, Ne.symm bd]
  · apply convex c hc (convexHull_mono ?_ inside)
    simp [Set.insert_subset_iff, ha, hb, hd, ac, bc, Ne.symm cd]
  · apply convex d hd (convexHull_mono ?_ inside)
    simp [Set.insert_subset_iff, ha, hb, hc, ad, bd, cd]

end ES79.Alternating
