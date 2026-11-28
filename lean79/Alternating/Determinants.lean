import ES8Cyclic
import Mathlib.Analysis.Convex.Combination

/-! Real-plane identities used by the alternating-triangle proof. -/

namespace ES79.Alternating

open ES8Geometry

theorem orient_swap_first (a b c : Point) : orient b a c = -orient a b c := by
  unfold orient
  ring

theorem orient_swap_last (a b c : Point) : orient a c b = -orient a b c := by
  unfold orient
  ring

theorem affine_sum (a b c d : Point) :
    orient a b c - orient a b d + orient a c d - orient b c d = 0 := by
  unfold orient
  ring

theorem grassmann_plucker (p a b c d : Point) :
    orient p a b * orient p c d - orient p a c * orient p b d +
      orient p a d * orient p b c = 0 := by
  unfold orient
  ring

def CyclicOn (p : Nat → Point) (word : List Nat) : Prop :=
  CyclicPositive word.length fun i => p (word[i]?.getD 0)

theorem positive_of_positions {p : Nat → Point} {word : List Nat} (cyclic : CyclicOn p word)
    {i j k : Nat} (ij : i < j) (jk : j < k) (bound : k < word.length) :
    0 < orient (p (word[i]?.getD 0)) (p (word[j]?.getD 0)) (p (word[k]?.getD 0)) :=
  cyclic i j k ij jk bound

/-- The three edge determinants are the barycentric numerators of `x`. -/
theorem triangle_barycentric (a b c x : Point) :
    orient b c x • a + orient c a x • b + orient a b x • c = orient a b c • x := by
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  all_goals unfold orient; ring

theorem triangle_barycentric_sum (a b c x : Point) :
    orient b c x + orient c a x + orient a b x = orient a b c := by
  unfold orient
  ring

/-- The intersection of the three inward closed half planes lies in the triangle. -/
theorem mem_triangle_of_edge_signs (a b c x : Point) (orientation : 0 < orient a b c)
    (ab : 0 ≤ orient a b x) (bc : 0 ≤ orient b c x) (ca : 0 ≤ orient c a x) :
    x ∈ convexHull ℝ ({a,b,c} : Set Point) := by
  let w : Fin 3 → ℝ := ![orient b c x, orient c a x, orient a b x]
  let pts : Fin 3 → Point := ![a,b,c]
  have nonnegative : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> first | exact bc | exact ca | exact ab
  have sum : (∑ i : Fin 3, w i) = orient a b c := by
    simpa [w, Fin.sum_univ_succ, Fin.sum_univ_two, add_assoc] using triangle_barycentric_sum a b c x
  have inside : ∀ i ∈ (Finset.univ : Finset (Fin 3)), pts i ∈ ({a,b,c} : Set Point) := by
    intro i _
    fin_cases i <;> simp [pts]
  have positive : 0 < ∑ i : Fin 3, w i := by rwa [sum]
  have member := Finset.centerMass_mem_convexHull Finset.univ nonnegative positive inside
  have moment : (∑ i : Fin 3, w i • pts i) = orient a b c • x := by
    simpa [w, pts, Fin.sum_univ_succ, Fin.sum_univ_two, add_assoc] using triangle_barycentric a b c x
  have atX : Finset.univ.centerMass w pts = x := by
    rw [Finset.centerMass, sum, moment, smul_smul, inv_mul_cancel₀ (ne_of_gt orientation), one_smul]
  rwa [atX] at member

theorem convex_halfplane (a b : Point) : Convex ℝ {x : Point | 0 ≤ orient a b x} := by
  intro x hx y hy u v hu hv huv
  change 0 ≤ orient a b x at hx
  change 0 ≤ orient a b y at hy
  change 0 ≤ orient a b (u • x + v • y)
  have identity : orient a b (u • x + v • y) = u * orient a b x + v * orient a b y := by
    simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (-(b.1-a.1)*a.2+(b.2-a.2)*a.1) * (-huv)
  rw [identity]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

theorem edge_sign_of_mem_triangle (a b c x : Point) (orientation : 0 ≤ orient a b c)
    (inside : x ∈ convexHull ℝ ({a,b,c} : Set Point)) : 0 ≤ orient a b x := by
  apply convexHull_min _ (convex_halfplane a b) inside
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with h | h | h <;> subst p
  · simp [orient]
  · simp [orient, mul_comm]
  · exact orientation

end ES79.Alternating
