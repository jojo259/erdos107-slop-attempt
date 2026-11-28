import Viewpoints.Rooted

/-! The finite radial order of the old points as seen from the first viewpoint. -/
namespace ES79.Viewpoints

open ES8Geometry ES8BalancedGeometry ES8CoordinateMaps ES79.Hexagons

structure RadialRanking (A : Finset Point) (q : Point) where
  point : Nat → Point
  atTip : point A.card = q
  oldImage : (Finset.range A.card).image point = A
  radial : ∀ a ∈ Finset.range A.card, ∀ b ∈ Finset.range A.card, a < b →
    (viewProject (point a)).1 < (viewProject (point b)).1

theorem chart_x_distinct {a b : Point} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0)
    (general : orient (0,0) a b ≠ 0) : (viewProject a).1 ≠ (viewProject b).1 := by
  intro equal
  apply general
  rw [ES7ProjectiveTransfer.radial_identity _ _ ha hb]
  change a.1*b.1*((viewProject b).1-(viewProject a).1) = 0
  rw [equal,sub_self,mul_zero]

theorem exists_radialRanking (A : Finset Point) (q : Point) (positive : ∀ p ∈ A, 0 < p.1)
    (general : ES8Final.GeneralPosition (insert (0,0) (insert q A))) :
    Nonempty (RadialRanking A q) := by
  classical
  let origin : Point := (0,0)
  have rootNew : origin ∉ A := by
    intro mem
    simpa [origin] using positive origin mem
  have xInj : Function.Injective (fun p : A => (viewProject p.val).1) := by
    intro u v same
    by_contra unequal
    have oldDistinct : u.val ≠ v.val := fun eq => unequal (Subtype.ext eq)
    have nu : origin ≠ u.val := fun eq => rootNew (eq.symm ▸ u.property)
    have nv : origin ≠ v.val := fun eq => rootNew (eq.symm ▸ v.property)
    have nonzero := general _ (Finset.mem_insert_self _ _)
      _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.property))
      _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem v.property)) nu oldDistinct nv
    exact chart_x_distinct (ne_of_gt (positive _ u.property)) (ne_of_gt (positive _ v.property)) nonzero same
  have chartGP (a b c : A) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
      orient (viewProject a.val) (viewProject b.val) (viewProject c.val) ≠ 0 := by
    apply chart_general (ne_of_gt (positive _ a.property)) (ne_of_gt (positive _ b.property))
      (ne_of_gt (positive _ c.property))
    exact general _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem a.property))
      _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem b.property))
      _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem c.property))
      (fun eq => ab (Subtype.ext eq)) (fun eq => bc (Subtype.ext eq)) (fun eq => ac (Subtype.ext eq))
  have config := ordered_configuration (fun p : A => viewProject p.val) xInj chartGP
  have count : Fintype.card A = A.card := Fintype.card_coe _
  rw [count] at config
  obtain ⟨chart,e,coords⟩ := config
  let f (i : Nat) : Point := if hi : i < A.card then (e ⟨i,hi⟩).val else q
  have decode {i : Nat} (hi : i < A.card) : f i = (e ⟨i,hi⟩).val := dif_pos hi
  refine ⟨⟨f,dif_neg (lt_irrefl _),?_,?_⟩⟩
  · ext p
    constructor
    · intro mem
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
      rw [decode (Finset.mem_range.mp hi)]
      exact (e _).property
    · intro mem
      let i := e.symm ⟨p,mem⟩
      refine Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,?_⟩
      rw [decode i.isLt]
      simp [i]
  · intro a ha b hb ab
    have ia := Finset.mem_range.mp ha
    have ib := Finset.mem_range.mp hb
    rw [decode ia,decode ib,← coords,← coords]
    exact chart.xOrder ab

namespace RadialRanking

variable {A : Finset Point} {q : Point}

theorem old_in (rank : RadialRanking A q) {i : Nat} (member : i ∈ Finset.range A.card) :
    rank.point i ∈ A := by
  have found := Finset.mem_image_of_mem rank.point member
  rwa [rank.oldImage] at found

theorem old_surjective (rank : RadialRanking A q) {p : Point} (member : p ∈ A) :
    ∃ i ∈ Finset.range A.card, rank.point i = p := by
  apply Finset.mem_image.mp
  rwa [rank.oldImage]

theorem old_inj (rank : RadialRanking A q) : Set.InjOn rank.point (↑(Finset.range A.card) : Set Nat) := by
  intro a ha b hb equal
  rcases lt_trichotomy a b with ab | rfl | ba
  · exact False.elim (ne_of_lt (rank.radial a ha b hb ab) (congrArg (fun p => (viewProject p).1) equal))
  · rfl
  · exact False.elim (ne_of_lt (rank.radial b hb a ha ba) (congrArg (fun p => (viewProject p).1) equal.symm))

theorem labelled_set (rank : RadialRanking A q) :
    ((insert A.card (Finset.range A.card)).image rank.point) = insert q A := by
  rw [Finset.image_insert,rank.atTip,rank.oldImage]

theorem labelled_inj (rank : RadialRanking A q) (qNew : q ∉ A) :
    Set.InjOn rank.point (↑(insert A.card (Finset.range A.card)) : Set Nat) := by
  intro a ha b hb equal
  rcases Finset.mem_insert.mp ha with rfl | oa
  · rcases Finset.mem_insert.mp hb with rfl | ob
    · rfl
    rw [rank.atTip] at equal
    exact False.elim (qNew (equal.symm ▸ rank.old_in ob))
  rcases Finset.mem_insert.mp hb with rfl | ob
  · rw [rank.atTip] at equal
    exact False.elim (qNew (equal ▸ rank.old_in oa))
  exact rank.old_inj oa ob equal

theorem labelled_general (rank : RadialRanking A q) (qNew : q ∉ A)
    (general : ES8Final.GeneralPosition (insert (0,0) (insert q A))) :
    ∀ a ∈ insert A.card (Finset.range A.card), ∀ b ∈ insert A.card (Finset.range A.card),
    ∀ c ∈ insert A.card (Finset.range A.card), a ≠ b → a ≠ c → b ≠ c →
      orient (rank.point a) (rank.point b) (rank.point c) ≠ 0 := by
  intro a ha b hb c hc ab ac bc
  have member (i : Nat) (hi : i ∈ insert A.card (Finset.range A.card)) :
      rank.point i ∈ insert (0,0) (insert q A) := by
    apply Finset.mem_insert_of_mem
    have found := Finset.mem_image_of_mem rank.point hi
    rwa [rank.labelled_set] at found
  have inj := rank.labelled_inj qNew
  exact general _ (member a ha) _ (member b hb) _ (member c hc)
    (fun eq => ab (inj ha hb eq)) (fun eq => bc (inj hb hc eq)) (fun eq => ac (inj ha hc eq))

theorem tip_x_distinct (rank : RadialRanking A q) (positive : ∀ a ∈ A, 0 < a.1) (negative : q.1 < 0)
    (general : ES8Final.GeneralPosition (insert (0,0) (insert q A))) {i : Nat} (hi : i ∈ Finset.range A.card) :
    (viewProject (rank.point A.card)).1 ≠ (viewProject (rank.point i)).1 := by
  rw [rank.atTip]
  have pos := positive _ (rank.old_in hi)
  have nonzero := general _ (Finset.mem_insert_self _ _)
    _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (rank.old_in hi)))
    (fun eq => (ne_of_lt negative) (congrArg Prod.fst eq).symm)
    (fun eq => (ne_of_lt (negative.trans pos)) (congrArg Prod.fst eq))
    (fun eq => (ne_of_gt pos) (congrArg Prod.fst eq).symm)
  exact chart_x_distinct (ne_of_lt negative) (ne_of_gt pos) nonzero

end RadialRanking

end ES79.Viewpoints
