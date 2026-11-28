import TwoViewpoints
import Balanced.NormalChart
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! Strict separators and supporting secants for finite sets. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES8Projective ES8CoordinateMaps
open ES79.Alternating ES79.Balanced ES79.Viewpoints

def StrictlySeparated (A B : Finset Point) : Prop :=
  ∃ u : Point, ∀ a ∈ A, ∀ b ∈ B, projection u a < projection u b

def SameSecantSide (A B : Finset Point) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ b ∈ B, ∀ b' ∈ B, 0 < orient a a' b * orient a a' b'

def MutuallyAvoiding (A B : Finset Point) : Prop :=
  StrictlySeparated A B ∧ SameSecantSide A B ∧ SameSecantSide B A

theorem general_mono {A B : Finset Point} (general : ES8Final.GeneralPosition B) (sub : A ⊆ B) :
    ES8Final.GeneralPosition A := by
  intro a ha b hb c hc ab bc ac
  exact general a (sub ha) b (sub hb) c (sub hc) ab bc ac

theorem projection_neg (u x : Point) : projection (-u) x = -projection u x := by
  simp only [projection,Prod.fst_neg,Prod.snd_neg]
  ring

theorem separated_symm {A B : Finset Point} (separated : StrictlySeparated A B) :
    StrictlySeparated B A := by
  obtain ⟨u,h⟩ := separated
  exact ⟨-u,fun b hb a ha => by
    rw [projection_neg,projection_neg]
    exact neg_lt_neg (h a ha b hb)⟩

theorem exterior_of_strict_projection {A : Finset Point} {x : Point} (u : Point)
    (above : ∀ a ∈ A, projection u x < projection u a) : x ∉ convexHull ℝ (↑A : Set Point) := by
  let region : Set Point := {p | projection u x < projection u p}
  have c : Convex ℝ region := by
    intro a ha b hb s t hs ht sum
    change projection u x < projection u (s • a+t • b)
    have eq : projection u (s • a+t • b) = s*projection u a+t*projection u b := by
      simp only [projection,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [eq]
    have pos : 0 < s*(projection u a - projection u x)+t*(projection u b - projection u x) := by
      have aPos : 0 < projection u a - projection u x := sub_pos.mpr ha
      have bPos : 0 < projection u b - projection u x := sub_pos.mpr hb
      rcases lt_or_eq_of_le hs with pos | zero
      · exact add_pos_of_pos_of_nonneg (mul_pos pos aPos) (mul_nonneg ht bPos.le)
      · have tPos : 0 < t := by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg hs aPos.le) (mul_pos tPos bPos)
    linarith only [pos,congrArg (projection u x * ·) sum]
  intro mem
  have atX := convexHull_min (show (↑A : Set Point) ⊆ region from fun a ha => above a ha) c mem
  exact (lt_irrefl (projection u x)) atX

theorem normal_for_exterior_point {A : Finset Point} {p : Point}
    (exterior : p ∉ convexHull ℝ (↑A : Set Point)) :
    ∃ u : Point, ∀ a ∈ A, 0 < projection u (a-p) := by
  have compact := A.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (↑A : Set Point)) compact.isClosed exterior
  let u : Point := (f (1,0),f (0,1))
  have repr (q : Point) : f q = projection u q := by
    have eq : q = q.1 • ((1,0) : Point) + q.2 • ((0,1) : Point) := by
      apply Prod.ext <;> simp
    calc
      f q = f (q.1 • ((1,0) : Point) + q.2 • ((0,1) : Point)) := congrArg f eq
      _ = projection u q := by rw [map_add,map_smul,map_smul]; unfold u projection; dsimp; ring
  refine ⟨u,fun a ha => ?_⟩
  have gap := below.trans (above a (subset_convexHull ℝ _ ha))
  rw [repr,repr] at gap
  rw [projection_sub]
  exact sub_pos.mpr gap

private theorem normalized_support {A : Finset Point} (size : 2 ≤ A.card)
    (positive : ∀ a ∈ A, 0 < a.1) (general : ES8Final.GeneralPosition (insert (0,0) A)) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 0 < orient a b (0,0) ∧
      ∀ z ∈ A, orient a b z ≤ 0 := by
  classical
  obtain ⟨rank⟩ := exists_radialRanking A (0,0) positive (by simpa using general)
  let U := (Finset.range A.card).erase 0
  let q i := viewProject (rank.point i)
  let slope i := ((q i).2-(q 0).2)/((q i).1-(q 0).1)
  have originIn : 0 ∈ Finset.range A.card := Finset.mem_range.mpr (by omega)
  have nonempty : (U.image slope).Nonempty := by
    refine ⟨slope 1,Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨by decide,Finset.mem_range.mpr ?_⟩)⟩
    omega
  obtain ⟨j,hj,highest⟩ := Finset.mem_image.mp (Finset.max'_mem _ nonempty)
  have jOld := Finset.mem_of_mem_erase hj
  have jPos : 0 < j := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hj)
  have jRank := rank.radial 0 originIn j jOld jPos
  refine ⟨rank.point 0,rank.old_in originIn, rank.point j,rank.old_in jOld, ?_,
    root_turn_of_radial_order (positive _ (rank.old_in originIn)) (positive _ (rank.old_in jOld)) jRank,?_⟩
  · intro eq
    exact (ne_of_lt jRank) (congrArg (fun p => (viewProject p).1) eq)
  · intro z hZ
    obtain ⟨i,hi,rfl⟩ := rank.old_surjective hZ
    by_cases zero : i = 0
    · subst i
      simp [orient]
    have iRank := rank.radial 0 originIn i hi (Nat.pos_of_ne_zero zero)
    change (q 0).1 < (q i).1 at iRank
    change (q 0).1 < (q j).1 at jRank
    have below : slope i ≤ slope j := by
      rw [highest]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨zero,hi⟩))
    have orientChart : orient (q 0) (q j) (q i) ≤ 0 := by
      have identity : orient (q 0) (q j) (q i) = ((q j).1-(q 0).1)*((q i).1-(q 0).1)*(slope i-slope j) := by
        have iSlope : ((q i).1-(q 0).1)*slope i = (q i).2-(q 0).2 := by
          rw [mul_comm]
          exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr iRank))
        have jSlope : ((q j).1-(q 0).1)*slope j = (q j).2-(q 0).2 := by
          rw [mul_comm]
          exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr jRank))
        unfold orient
        linear_combination (-((q j).1-(q 0).1))*iSlope + ((q i).1-(q 0).1)*jSlope
      rw [identity]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (sub_pos.mpr jRank) (sub_pos.mpr iRank)).le (sub_nonpos.mpr below)
    have x0 := positive _ (rank.old_in originIn)
    have xj := positive _ (rank.old_in jOld)
    have xi := positive _ (rank.old_in hi)
    change orient (viewProject (rank.point 0)) (viewProject (rank.point j)) (viewProject (rank.point i)) ≤ 0 at orientChart
    rw [viewProject_orient _ _ _ (ne_of_gt x0) (ne_of_gt xj) (ne_of_gt xi)] at orientChart
    have denom := mul_pos (mul_pos x0 xj) xi
    rw [div_eq_mul_inv] at orientChart
    exact nonpos_of_mul_nonpos_left orientChart (inv_pos.mpr denom)

/-- An exterior viewpoint sees a supporting line through an actual pair. -/
theorem visible_support_pair (A : Finset Point) (p : Point) (size : 2 ≤ A.card)
    (general : ES8Final.GeneralPosition (insert p A)) (exterior : p ∉ convexHull ℝ (↑A : Set Point)) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 0 < orient a b p ∧ ∀ z ∈ A, orient a b z ≤ 0 := by
  classical
  obtain ⟨u,strict⟩ := normal_for_exterior_point exterior
  have nonempty : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := nonempty
  have nonzero : u ≠ (0,0) := by
    intro zero
    simpa [zero,projection] using strict a ha
  have detPos := norm_square_positive nonzero
  let f := separatingMap p u
  have fInj := separatingMap_inj p u detPos
  have pZero : f p = (0,0) := separatingMap_root p u
  let B := A.image f
  have Bcard : 2 ≤ B.card := by rwa [Finset.card_image_of_injective _ fInj]
  have pos (b : Point) (hb : b ∈ B) : 0 < b.1 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact strict x hx
  have gen : ES8Final.GeneralPosition (insert (0,0) B) := by
    simpa only [Finset.image_insert,pZero] using
      general_image f _ general (ne_of_gt detPos) (separatingMap_orient p u)
  obtain ⟨b,hb,c,hc,bc,outside,inside⟩ := normalized_support Bcard pos gen
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
  refine ⟨x,hx,y,hy,ne_of_apply_ne _ bc,?_,?_⟩
  · rw [← pZero,separatingMap_orient] at outside
    exact pos_of_mul_pos_right outside detPos.le
  · intro z hz
    have turn := inside (f z) (Finset.mem_image_of_mem _ hz)
    rw [separatingMap_orient] at turn
    exact nonpos_of_mul_nonpos_right turn detPos

theorem strict_augmented_of_visible_pair {A B : Finset Point} {p a b : Point}
    (inside : ∀ z ∈ B, orient a b z ≤ 0)
    (outsideA : ∀ z ∈ A, 0 < orient a b z) (outsideP : 0 < orient a b p) :
    StrictlySeparated B (insert p A) := by
  let u : Point := (-(b.2-a.2),b.1-a.1)
  have eq (z : Point) : orient a b z = projection u z - projection u a := by
    unfold orient projection u
    dsimp
    ring
  refine ⟨u,fun z hz x hx => ?_⟩
  have less := inside z hz
  rw [eq] at less
  have more : 0 < orient a b x := (Finset.mem_insert.mp hx).elim (fun equal => equal.symm ▸ outsideP) (outsideA x)
  rw [eq] at more
  linarith

theorem convexHull_subset_of_nonpositive {A : Finset Point} {a b : Point}
    (under : ∀ z ∈ A, orient a b z ≤ 0) {p : Point} (inside : p ∈ convexHull ℝ (↑A : Set Point)) :
    orient a b p ≤ 0 := by
  have lower : ↑A ⊆ {z : Point | 0 ≤ orient b a z} := by
    intro z hz
    rw [Set.mem_setOf_eq,orient_swap_first]
    exact neg_nonneg.mpr (under z hz)
  have turn := convexHull_min lower (convex_halfplane b a) inside
  change 0 ≤ orient b a p at turn
  rwa [orient_swap_first,neg_nonneg] at turn

end ES79.MutualAvoidance
