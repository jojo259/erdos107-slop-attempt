import MutualAvoidance.SideTransitions

/-! Radial orders retain their handedness along every opposite secant-free hull. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating ES79.Balanced ES79.Viewpoints

structure RootedOrder (A : Finset Point) (p : Point) where
  point : Nat → Point
  cover : (Finset.range A.card).image point = A
  inj : Set.InjOn point (↑(Finset.range A.card) : Set Nat)
  turns : ∀ i j, i < j → j < A.card → 0 < orient (point i) (point j) p
  packets : RealizedPackets point (↑(Finset.range A.card) : Set Nat)

namespace RootedOrder

variable {A : Finset Point} {p : Point}

theorem mem_old (order : RootedOrder A p) {i : Nat} (bound : i < A.card) : order.point i ∈ A := by
  have mem := Finset.mem_image_of_mem order.point (Finset.mem_range.mpr bound)
  rwa [order.cover] at mem

theorem index_old (order : RootedOrder A p) {v : Point} (mem : v ∈ A) :
    ∃ i, i < A.card ∧ order.point i = v := by
  have membership : v ∈ (Finset.range A.card).image order.point := by rwa [order.cover]
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp membership
  exact ⟨i,Finset.mem_range.mp hi,rfl⟩

end RootedOrder

theorem rooted_order_exists (A : Finset Point) (p : Point) (nonempty : A.Nonempty)
    (general : ES8Final.GeneralPosition (insert p A))
    (halfplane : ∃ u : Point, ∀ a ∈ A, 0 < projection u (a-p)) : Nonempty (RootedOrder A p) := by
  classical
  obtain ⟨u,positive⟩ := halfplane
  obtain ⟨a,ha⟩ := nonempty
  have nonzero : u ≠ (0,0) := by
    intro zero
    simpa [zero,projection] using positive a ha
  have detPos := norm_square_positive nonzero
  let f := separatingMap p u
  have fInj := separatingMap_inj p u detPos
  have fZero : f p = (0,0) := separatingMap_root p u
  let A' := A.image f
  have card : A'.card = A.card := Finset.card_image_of_injective _ fInj
  have pos (z : Point) (hz : z ∈ A') : 0 < z.1 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact positive x hx
  have gp : ES8Final.GeneralPosition (insert (0,0) (insert (0,0) A')) := by
    simpa only [Finset.insert_idem,Finset.image_insert,fZero] using
      general_image f (insert p A) general (ne_of_gt detPos) (separatingMap_orient p u)
  obtain ⟨rank⟩ := exists_radialRanking A' (0,0) pos gp
  let g := Function.invFun f
  have inverse : Function.LeftInverse g f := Function.leftInverse_invFun fInj
  let q := g ∘ rank.point
  have old_pos {i : Nat} (bound : i < A.card) : 0 < (rank.point i).1 :=
    pos _ (rank.old_in (Finset.mem_range.mpr (card.symm ▸ bound)))
  have forwards {i : Nat} (bound : i < A.card) : f (q i) = rank.point i := by
    have mem := rank.old_in (Finset.mem_range.mpr (card.symm ▸ bound))
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp mem
    change f (g (rank.point i)) = rank.point i
    rw [← eq,inverse x]
  have cover : (Finset.range A.card).image q = A := by
    change (Finset.range A.card).image (g ∘ rank.point) = A
    rw [← card,← Finset.image_image,rank.oldImage]
    change (A.image f).image g = A
    rw [Finset.image_image]
    exact Finset.image_congr (fun x _ => inverse x) |>.trans Finset.image_id
  have qIn {i : Nat} (hi : i < A.card) : q i ∈ A := by
    have mem := Finset.mem_image_of_mem q (Finset.mem_range.mpr hi)
    rwa [cover] at mem
  have qInj : Set.InjOn q (↑(Finset.range A.card) : Set Nat) := by
    intro i hi j hj eq
    have i' : i < A.card := Finset.mem_range.mp hi
    have j' : j < A.card := Finset.mem_range.mp hj
    have same := congrArg f eq
    rw [forwards i',forwards j'] at same
    exact rank.old_inj (Finset.mem_range.mpr (card.symm ▸ i')) (Finset.mem_range.mpr (card.symm ▸ j')) same
  have qGeneral (i j k : Nat) (hi : i < A.card) (hj : j < A.card) (hk : k < A.card)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : orient (q i) (q j) (q k) ≠ 0 := by
    have h {i j : Nat} (hi : i < A.card) (hj : j < A.card) (ne : i ≠ j) : q i ≠ q j :=
      fun eq => ne (qInj (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) eq)
    exact general _ (Finset.mem_insert_of_mem (qIn hi)) _ (Finset.mem_insert_of_mem (qIn hj))
      _ (Finset.mem_insert_of_mem (qIn hk)) (h hi hj ij) (h hj hk jk) (h hi hk ik)
  have ranks {i j : Nat} (ij : i < j) (hj : j < A.card) :
      (viewProject (rank.point i)).1 < (viewProject (rank.point j)).1 :=
    rank.radial i (Finset.mem_range.mpr (card.symm ▸ ij.trans hj)) j (Finset.mem_range.mpr (card.symm ▸ hj)) ij
  refine ⟨⟨q,cover,qInj,?_,?_⟩⟩
  · intro i j ij hj
    have old := root_turn_of_radial_order (old_pos (ij.trans hj)) (old_pos hj) (ranks ij hj)
    rw [← forwards (ij.trans hj),← forwards hj,← fZero,separatingMap_orient] at old
    exact pos_of_mul_pos_right old detPos.le
  constructor
  · exact fun i hi j hj k hk => qGeneral i j k (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
  · intro i hi j hj k hk l hl ij jk kl
    have bi := Finset.mem_range.mp hi
    have bj := Finset.mem_range.mp hj
    have bk := Finset.mem_range.mp hk
    have bl := Finset.mem_range.mp hl
    have transfer (a b c : Nat) (ha : a < A.card) (hb : b < A.card) (hc : c < A.card) :
        orient (viewProject (rank.point a)) (viewProject (rank.point b)) (viewProject (rank.point c)) =
          (u.1^2+u.2^2) * orient (q a) (q b) (q c) / ((rank.point a).1*(rank.point b).1*(rank.point c).1) := by
      rw [viewProject_orient _ _ _ (ne_of_gt (old_pos ha)) (ne_of_gt (old_pos hb)) (ne_of_gt (old_pos hc))]
      congr 1
      rw [← forwards ha,← forwards hb,← forwards hc,separatingMap_orient]
    have nz {a b c : Nat} (ha : a < A.card) (hb : b < A.card) (hc : c < A.card)
        (ab : a < b) (bc : b < c) : orient (viewProject (rank.point a)) (viewProject (rank.point b))
          (viewProject (rank.point c)) ≠ 0 := by
      rw [transfer a b c ha hb hc]
      exact div_ne_zero (mul_ne_zero (ne_of_gt detPos) (qGeneral a b c ha hb hc
        (ne_of_lt ab) (ne_of_lt (ab.trans bc)) (ne_of_lt bc)))
        (ne_of_gt (mul_pos (mul_pos (old_pos ha) (old_pos hb)) (old_pos hc)))
    have signEq (a b c : Nat) (ha : a < A.card) (hb : b < A.card) (hc : c < A.card) :
        turnSign (viewProject (rank.point a)) (viewProject (rank.point b)) (viewProject (rank.point c)) =
          orientationSign q a b c := by
      apply Bool.eq_iff_iff.mpr
      simp only [turnSign,orientationSign_true,decide_eq_true_eq,transfer a b c ha hb hc]
      rw [div_pos_iff_of_pos_right (mul_pos (mul_pos (old_pos ha) (old_pos hb)) (old_pos hc))]
      exact mul_pos_iff_of_pos_left detPos
    rw [← signEq i j k bi bj bk,← signEq i j l bi bj bl,← signEq i k l bi bk bl,← signEq j k l bj bk bl]
    exact ordered_turnSigns _ _ _ _ (ranks ij bj) (ranks jk bk) (ranks kl bl)
      (nz bi bj bk ij jk) (nz bi bj bl ij (jk.trans kl)) (nz bi bk bl (ij.trans jk) kl) (nz bj bk bl jk kl)

end ES79.MutualAvoidance
