import Balanced.Intervals
import ES8Geometry

/-! Strict line separation of labelled point sets. -/
namespace ES79.Balanced

open ES8Geometry

def projection (direction p : Point) : ℝ := direction.1*p.1 + direction.2*p.2

def StrictSide {α : Type*} (p : α → Point) (direction : Point) (side : Finset α) : Prop :=
  ∀ a ∈ side, ∀ b ∉ side, projection direction (p a) < projection direction (p b)

theorem strictSide_unique {α : Type*} [DecidableEq α] {p : α → Point}
    {direction : Point} {S T : Finset α} (same : S.card = T.card)
    (sSide : StrictSide p direction S) (tSide : StrictSide p direction T) : S = T := by
  classical
  by_contra unequal
  have notSubST : ¬ S ⊆ T := fun sub => unequal (Finset.eq_of_subset_of_card_le sub same.ge)
  have notSubTS : ¬ T ⊆ S := fun sub => unequal (Finset.eq_of_subset_of_card_le sub same.le).symm
  obtain ⟨a, inS, notT⟩ := Finset.not_subset.mp notSubST
  obtain ⟨b, inT, notS⟩ := Finset.not_subset.mp notSubTS
  exact (lt_asymm (sSide a inS b notS)) (tSide b inT a notT)

theorem strictSide_subset {α : Type*} {p : α → Point} {u : Point} {S T : Finset α}
    (size : S.card ≤ T.card) (small : StrictSide p u S) (large : StrictSide p u T) : S ⊆ T := by
  classical
  by_contra missing
  have other : ¬ T ⊆ S := by
    intro sub
    have equal := Finset.eq_of_subset_of_card_le sub size
    apply missing
    rw [equal]
  obtain ⟨a,inS,notT⟩ := Finset.not_subset.mp missing
  obtain ⟨b,inT,notS⟩ := Finset.not_subset.mp other
  exact (lt_asymm (small a inS b notS)) (large b inT a notT)

theorem strictSide_threshold {α : Type*} [Fintype α] [DecidableEq α] {p : α → Point}
    {direction : Point} {side : Finset α} (separated : StrictSide p direction side) :
    ∃ t : ℝ, (∀ a ∈ side, projection direction (p a) < t) ∧
      (∀ b ∉ side, t < projection direction (p b)) := by
  classical
  let value (i : α) := projection direction (p i)
  have apart : ∀ x ∈ side.image value, ∀ y ∈ sideᶜ.image value, x < y := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact separated a ha b (Finset.mem_compl.mp hb)
  obtain ⟨t,below,above⟩ := exists_strict_threshold (side.image value) (sideᶜ.image value) apart
  exact ⟨t,fun a ha => below _ (Finset.mem_image_of_mem _ ha),
    fun b hb => above _ (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hb))⟩

theorem strictSide_add {α : Type*} {p : α → Point} {u v : Point}
    {side : Finset α} (uSide : StrictSide p u side) (vSide : StrictSide p v side) :
    StrictSide p (u+v) side := by
  have add (x : Point) : projection (u+v) x = projection u x + projection v x := by
    simp only [projection,Prod.fst_add,Prod.snd_add]
    ring
  intro a ha b hb
  rw [add,add]
  exact add_lt_add (uSide a ha b hb) (vSide a ha b hb)

theorem strictSide_pos_smul {α : Type*} {p : α → Point} {u : Point}
    {side : Finset α} (separated : StrictSide p u side) {r : ℝ} (pos : 0 < r) :
    StrictSide p (r • u) side := by
  have mul (x : Point) : projection (r • u) x = r * projection u x := by
    simp only [projection,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  intro a ha b hb
  rw [mul,mul]
  exact mul_lt_mul_of_pos_left (separated a ha b hb) pos

theorem strictSide_compl {α : Type*} [Fintype α] [DecidableEq α] {p : α → Point}
    {direction : Point} {side : Finset α} (separated : StrictSide p direction side) :
    StrictSide p (-direction) sideᶜ := by
  intro a ha b hb
  have ha' : a ∉ side := Finset.mem_compl.mp ha
  have hb' : b ∈ side := Classical.byContradiction (fun notSide => hb (Finset.mem_compl.mpr notSide))
  have neg (x : Point) : projection (-direction) x = -projection direction x := by
    simp only [projection,Prod.fst_neg,Prod.snd_neg]
    ring
  rw [neg,neg]
  exact neg_lt_neg (separated b hb' a ha')

theorem strictSide_zero_impossible {α : Type*} {p : α → Point} {side : Finset α}
    (inSide : side.Nonempty) (outside : ∃ b : α, b ∉ side) :
    ¬ StrictSide p (0,0) side := by
  intro separated
  obtain ⟨a,ha⟩ := inSide
  obtain ⟨b,hb⟩ := outside
  simpa [projection] using separated a ha b hb

theorem strictSide_of_tie_break {α : Type*} [Fintype α] [DecidableEq α] (p : α → Point)
    (S : Finset α) (u v : Point)
    (weak : ∀ a ∈ S, ∀ b ∉ S, projection u (p a) ≤ projection u (p b))
    (breakTie : ∀ a ∈ S, ∀ b ∉ S, projection u (p a) = projection u (p b) →
      projection v (p a) < projection v (p b)) : ∃ w, StrictSide p w S := by
  classical
  let ratio (ab : α × α) := |projection v (p ab.2) - projection v (p ab.1)| /
    (projection u (p ab.2) - projection u (p ab.1))
  let pairs := (S ×ˢ Sᶜ).filter (fun ab => projection u (p ab.1) < projection u (p ab.2))
  obtain ⟨t,lower,_⟩ := exists_strict_threshold (pairs.image ratio) ∅ (by simp)
  refine ⟨t • u + v,fun a ha b hb => ?_⟩
  have sum (x : Point) : projection (t • u + v) x =
      t * projection u x + projection v x := by
    simp only [projection,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [sum,sum]
  rcases lt_or_eq_of_le (weak a ha b hb) with gap | tie
  · have crossed := lower (ratio (a,b)) (Finset.mem_image_of_mem _ (by simp [pairs,ha,hb,gap]))
    have diff := (div_lt_iff₀ (sub_pos.mpr gap)).mp crossed
    have absolute := neg_abs_le (projection v (p b) - projection v (p a))
    change |projection v (p b) - projection v (p a)| <
      t * (projection u (p b) - projection u (p a)) at diff
    linarith only [diff,absolute]
  · rw [tie]
    exact add_lt_add_right (breakTie a ha b hb tie) _

theorem horizontal_sides_in_sweeps {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Point) (sides : Finset (Finset α)) {x : ℝ}
    (horizontal : ∀ S ∈ sides, StrictSide p (x,0) S) :
    ∃ t, ∀ S ∈ sides, StrictSide p (t,1) S ∧ StrictSide p (t,-1) S := by
  classical
  let ratios : Finset ℝ := ((sides ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
    (fun h => h.2.1 ∈ h.1 ∧ h.2.2 ∉ h.1)).image (fun h =>
      |(p h.2.2).2 - (p h.2.1).2| / (x * ((p h.2.2).1 - (p h.2.1).1)))
  obtain ⟨t,below,_⟩ := exists_strict_threshold ratios ∅ (by simp)
  refine ⟨t*x,fun S hS => ?_⟩
  have dominates (a : α) (ha : a ∈ S) (b : α) (hb : b ∉ S) :
      |(p b).2 - (p a).2| < t * (x * ((p b).1 - (p a).1)) := by
    have gap := horizontal S hS a ha b hb
    simp only [projection,zero_mul,add_zero] at gap
    have positive : 0 < x * ((p b).1 - (p a).1) := by rw [mul_sub]; linarith
    apply (div_lt_iff₀ positive).mp
    exact below _ (Finset.mem_image.mpr ⟨(S,a,b), by simp [hS,ha,hb],rfl⟩)
  constructor
  · intro a ha b hb
    have strict := neg_lt_neg (dominates a ha b hb)
    have bound := neg_abs_le ((p b).2 - (p a).2)
    simp only [projection,one_mul]
    linarith only [strict, bound]
  · intro a ha b hb
    have strict := (le_abs_self ((p b).2 - (p a).2)).trans_lt (dominates a ha b hb)
    simp only [projection,neg_mul,one_mul]
    linarith

theorem direction_of_sides_in_both_sweeps {α : Type*} {p : α → Point}
    (sides : Finset (Finset α)) {t s : ℝ}
    (upper : ∀ S ∈ sides, StrictSide p (t,1) S)
    (lower : ∀ S ∈ sides, StrictSide p (s,-1) S) :
    ∀ S ∈ sides, StrictSide p (t+s,0) S := by
  intro S hS
  simpa only [Prod.mk_add_mk, add_neg_cancel] using strictSide_add (upper S hS) (lower S hS)

theorem common_direction_of_insert {α : Type*} [Fintype α] [DecidableEq α] {p : α → Point}
    {side : Finset α} {root : α} (notIn : root ∉ side) {u v : Point}
    (small : StrictSide p u side) (large : StrictSide p v (insert root side)) :
    ∃ w, StrictSide p w side ∧ StrictSide p w (insert root side) := by
  obtain ⟨b,insideU,outsideU⟩ := strictSide_threshold small
  obtain ⟨c,insideV,outsideV⟩ := strictSide_threshold large
  let uValue (x : α) := projection u (p x) - b
  let vValue (x : α) := projection v (p x) - c
  let left := -vValue root
  let right := uValue root
  have leftPos : 0 < left := by
    dsimp [left,vValue]
    linarith [insideV root (by simp)]
  have rightPos : 0 < right := sub_pos.mpr (outsideU root notIn)
  let w : Point := left • u + right • v
  let value (x : α) := left * uValue x + right * vValue x
  have atRoot : value root = 0 := by dsimp [value,left,right]; ring
  have negative (x : α) (hx : x ∈ side) : value x < 0 :=
    add_neg (mul_neg_of_pos_of_neg leftPos (sub_neg.mpr (insideU x hx)))
      (mul_neg_of_pos_of_neg rightPos (sub_neg.mpr (insideV x (Finset.mem_insert_of_mem hx))))
  have positive (x : α) (hx : x ∉ insert root side) : 0 < value x :=
    add_pos (mul_pos leftPos (sub_pos.mpr (outsideU x (fun inSmall => hx (Finset.mem_insert_of_mem inSmall)))))
      (mul_pos rightPos (sub_pos.mpr (outsideV x hx)))
  have less {x y : α} (lt : value x < value y) : projection w (p x) < projection w (p y) := by
    have matrix (z : α) : projection w (p z) = value z + (left*b + right*c) := by
      simp only [w,projection,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        value,uValue,vValue]
      ring
    rw [matrix,matrix]
    exact add_lt_add_left lt _
  refine ⟨w, ?_, ?_⟩
  · intro x hx y hy
    apply less
    by_cases atRootY : y = root
    · subst y
      rw [atRoot]
      exact negative x hx
    exact (negative x hx).trans (positive y (by simp [atRootY,hy]))
  · intro x hx y hy
    apply less
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [atRoot]
      exact positive y hy
    · exact (negative x hx').trans (positive y hy)

end ES79.Balanced
