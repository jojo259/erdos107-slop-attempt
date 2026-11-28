import Balanced.RootFinish

/-! The balanced-cut alternative on thirty-three points. -/
namespace ES79.Balanced

open ES8Geometry ES8BalancedGeometry ES8Projective ES8CoordinateMaps ES79.Hexagons

set_option maxRecDepth 4096

/-- Two strict sides of one line, of sizes sixteen and seventeen, each
with six points in convex position. -/
def HasBalancedHexagonCut (S : Finset Point) : Prop :=
  ∃ (L R : Finset Point) (u : Point) (t : ℝ),
    L.card = 16 ∧ R.card = 17 ∧ L ∪ R = S ∧
      (∀ x ∈ L, projection u x < t) ∧ (∀ x ∈ R, t < projection u x) ∧
      HasConvexHexagon (↑L : Set Point) ∧ HasConvexHexagon (↑R : Set Point)

private theorem rooted_radial_configuration (input : Configuration 33) :
    ∃ e : Fin 33 ≃ Fin 33,
      let q (i : Fin 33) := shift (input.point 0) (input.point (e i))
      q 0 = (0,0) ∧ (∀ i, 0 < i → 0 < (q i).1) ∧
      ∀ i j, 0 < i → i < j → (project (q i)).1 < (project (q j)).1 := by
  let r := input.point 0
  let p (i : Fin 32) := shift r (input.point i.succ)
  have pos (i : Fin 32) : 0 < (p i).1 := by
    change 0 < (input.point i.succ).1 - (input.point 0).1
    exact sub_pos.mpr (input.xOrder (Fin.succ_pos _))
  have rootZero : shift r r = (0,0) := by apply Prod.ext <;> simp [shift]
  have radial (i j : Fin 32) (ij : i ≠ j) : orient (0,0) (p i) (p j) ≠ 0 := by
    change orient (0,0) (shift r (input.point i.succ)) (shift r (input.point j.succ)) ≠ 0
    rw [← rootZero,shift_orient]
    exact generalPosition_any input _ _ _ (Fin.succ_ne_zero _).symm
      (fun eq => ij (Fin.succ_inj.mp eq)) (Fin.succ_ne_zero _).symm
  have general (i j k : Fin 32) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
      orient (p i) (p j) (p k) ≠ 0 := by
    unfold p
    rw [shift_orient]
    exact generalPosition_any input _ _ _ (fun eq => ij (Fin.succ_inj.mp eq))
      (fun eq => jk (Fin.succ_inj.mp eq)) (fun eq => ik (Fin.succ_inj.mp eq))
  obtain ⟨chart,e,coords⟩ := ordered_projective_chart p pos radial general
  let perm := (finSuccEquiv 32).trans ((Equiv.optionCongr e).trans (finSuccEquiv 32).symm)
  have atZero : perm 0 = 0 := by simp [perm]
  have atSucc (i : Fin 32) : perm i.succ = (e i).succ := by simp [perm]
  refine ⟨perm,?_⟩
  dsimp only
  refine ⟨by rw [atZero]; exact rootZero,?_,?_⟩
  · intro i hi
    refine Fin.cases ?_ (fun j => ?_) i hi
    · simp
    · intro _
      rw [atSucc]
      exact pos _
  · intro i j hi ij
    revert hi ij
    refine Fin.cases ?_ (fun a => ?_) i
    · simp
    refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · intro _ order
      rw [atSucc,atSucc]
      exact by simpa only [coords] using (chart.xOrder (Fin.succ_lt_succ_iff.mp order))

theorem heptagon_or_balanced_hexagons (S : Finset Point) (size : S.card = 33)
    (general : ES8Final.GeneralPosition S) :
    ES7Geometry.HasConvexHeptagon (↑S : Set Point) ∨ HasBalancedHexagonCut S := by
  classical
  let pts : S → Point := Subtype.val
  obtain ⟨h,separating⟩ := ES8Final.exists_separating_shear pts Subtype.val_injective
  have noThree (i j k : S) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
      orient (ES8Final.shear h (pts i)) (ES8Final.shear h (pts j)) (ES8Final.shear h (pts k)) ≠ 0 := by
    rw [ES8Final.shear_orient]
    exact general _ i.property _ j.property _ k.property
      (fun eq => ij (Subtype.ext eq)) (fun eq => jk (Subtype.ext eq)) (fun eq => ik (Subtype.ext eq))
  have config := ordered_configuration (fun i => ES8Final.shear h (pts i)) separating noThree
  have labelsCard : Fintype.card S = 33 := by simpa using size
  rw [labelsCard] at config
  obtain ⟨input,label,coordinates⟩ := config
  obtain ⟨e,root,pos,radial⟩ := rooted_radial_configuration input
  let r := input.point 0
  let orig (i : Fin 33) := pts (label (e i))
  let f := shift r ∘ ES8Final.shear h
  let q (i : Fin 33) := shift r (input.point (e i))
  have transformed (i : Fin 33) : q i = f (orig i) := by simp [q,f,orig,coordinates]
  have fInj : Function.Injective f := (shift_injective r).comp (ES8Final.shear_injective h)
  have maps (T : Set Point) : MapsHull f T := by
    intro A hA x hx hxA
    change shift r (ES8Final.shear h x) ∈ convexHull ℝ ((shift r ∘ ES8Final.shear h) '' A)
    rw [Set.image_comp]
    exact shift_mapsHull r _ _ (Set.image_mono hA) _ ⟨x,hx,rfl⟩ (ES8Final.shear_mapsHull h T A hA x hx hxA)
  have origIn (i : Fin 33) : orig i ∈ S := (label (e i)).property
  have origInj : Function.Injective orig := Subtype.val_injective.comp (label.injective.comp e.injective)
  have covering : Set.range orig = (↑S : Set Point) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact origIn i
    · intro hx
      exact ⟨e.symm (label.symm ⟨x,hx⟩),by simp [orig,pts]⟩
  have qSense (I : Finset (Fin 33)) : q '' (↑I : Set (Fin 33)) = f '' (↑(I.image orig) : Set Point) := by
    rw [Finset.coe_image, ← Set.image_comp]
    exact congrArg (fun g : Fin 33 → Point => g '' (↑I : Set (Fin 33))) (funext transformed)
  have xInj : Function.Injective (fun i => (q i).1) := by
    intro a b eq
    apply e.injective
    apply input.xOrder.injective
    change (input.point (e a)).1 - r.1 = (input.point (e b)).1 - r.1 at eq
    linarith
  have gp (a b c : Fin 33) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      orient (q a) (q b) (q c) ≠ 0 := by
    unfold q
    rw [shift_orient]
    exact generalPosition_any input _ _ _ (fun eq => ab (e.injective eq))
      (fun eq => bc (e.injective eq)) (fun eq => ac (e.injective eq))
  by_cases found : ∃ (U : SmallSide) (u : Point), StrictSide q u U.val ∧
      HasConvexHexagon (q '' (↑U.val : Set (Fin 33)))
  · right
    obtain ⟨U,u,uSide,first⟩ := found
    have second := complementary_hexagon (fun _ _ eq => xInj (congrArg Prod.fst eq)) gp U
    let L := U.val.image orig
    let R := U.valᶜ.image orig
    have lCard : L.card = 16 := (Finset.card_image_of_injective _ origInj).trans U.property
    have rCard : R.card = 17 := (Finset.card_image_of_injective _ origInj).trans (by simp [Finset.card_compl,U.property])
    have reunion : L ∪ R = S := by
      ext x
      constructor
      · rintro hx
        rcases Finset.mem_union.mp hx with atL | atR
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp atL
          exact origIn i
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp atR
          exact origIn i
      · intro hx
        obtain ⟨i,rfl⟩ := (show x ∈ Set.range orig by rw [covering]; exact hx)
        by_cases inside : i ∈ U.val
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ inside)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr inside))
    obtain ⟨t,below,above⟩ := strictSide_threshold uSide
    let normal : Point := (u.1,u.2+h*u.1)
    have affine (i : Fin 33) : projection u (q i) = projection normal (orig i) - projection u r := by
      rw [transformed]
      unfold f normal projection shift ES8Final.shear
      dsimp
      ring
    rw [qSense] at first second
    refine ⟨L,R,normal,t+projection u r,lCard,rCard,reunion,?_,?_,
      hexagon_pullback f _ fInj.injOn (maps _) first,hexagon_pullback f _ fInj.injOn (maps _) second⟩
    · intro x hx
      obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hx
      have gap := below i mem
      rw [affine] at gap
      linarith
    · intro x hx
      obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hx
      have gap := above i (Finset.mem_compl.mp mem)
      rw [affine] at gap
      linarith
  · left
    have polygon := heptagon_in_rooted_branch q root pos radial xInj gp
      (fun U u side hex => found ⟨U,u,side,hex⟩)
    have range : Set.range q = f '' (↑S : Set Point) := by
      rw [← covering, ← Set.range_comp]
      exact congrArg Set.range (funext transformed)
    rw [range] at polygon
    exact ES7ProjectiveTransfer.heptagon_pullback f _ fInj.injOn (maps _) polygon

#print axioms heptagon_or_balanced_hexagons

end ES79.Balanced
