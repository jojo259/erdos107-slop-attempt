import Balanced.IncidenceCount
import Balanced.NormalChart
import ES6CornerDeletion

/-! The points removable from one strict seventeen-side. -/
namespace ES79.Balanced

open ES8Geometry ES79.Hexagons

set_option maxRecDepth 4096

def Removable (p : Fin 33 → Point) (S : LargeSide) (b : Fin 33) : Prop :=
  ∃ u, StrictSide p u S.val ∧ IsStrictMaximum (fun a => projection u (p a)) S.val b

theorem removable_of_pair {p : Fin 33 → Point} {U : SmallSide} {V : LargeSide}
    (pair : (U,V) ∈ cutPairs p) : ∃ b, U.val = V.val.erase b ∧ Removable p V b := by
  classical
  obtain ⟨u,uSide,vSide⟩ := (mem_cutPairs (p := p) (s := (U,V))).mp pair
  have sub := strictSide_subset (U.property.trans_le (by rw [V.property]; decide)) uSide vSide
  have missing : (V.val \ U.val).Nonempty := by
    have sizes := Finset.card_sdiff_of_subset sub
    rw [V.property,U.property] at sizes
    apply Finset.card_pos.mp
    rw [sizes]
    decide
  obtain ⟨b,hb⟩ := missing
  obtain ⟨inV,notU⟩ := Finset.mem_sdiff.mp hb
  have equal : U.val = V.val.erase b := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      exact Finset.mem_erase.mpr ⟨fun eq => notU (eq ▸ ha),sub ha⟩
    · rw [Finset.card_erase_of_mem inV,V.property,U.property]
  refine ⟨b,equal,u,vSide,inV,fun a ha ab => ?_⟩
  apply uSide a _ b notU
  rw [equal]
  exact Finset.mem_erase.mpr ⟨ab,ha⟩

theorem small_side_of_removable {p : Fin 33 → Point} {V : LargeSide} {b : Fin 33}
    (removable : Removable p V b) :
    ∃ U : SmallSide, U.val = V.val.erase b ∧ (U,V) ∈ cutPairs p := by
  obtain ⟨u,side,maximal⟩ := removable
  let U : SmallSide := ⟨V.val.erase b,by rw [Finset.card_erase_of_mem maximal.1,V.property]⟩
  refine ⟨U,rfl,(mem_cutPairs (p := p) (s := (U,V))).mpr ⟨u,?_,side⟩⟩
  intro a ha c hc
  obtain ⟨ab,inV⟩ := Finset.mem_erase.mp ha
  by_cases eq : c = b
  · exact eq ▸ maximal.2 a inV ab
  exact side a inV c (fun mem => hc (Finset.mem_erase.mpr ⟨eq,mem⟩))

private theorem max_at_normalChart {p : Fin 33 → Point} {V : LargeSide} {a b : Fin 33}
    (inside : a ∈ V.val) (outside : b ∉ V.val) {x : Fin 33} (removable : Removable p V x) :
    ∃ t, StrictSide p (normalAt (p b - p a) t) V.val ∧
      IsStrictMaximum (fun z => projection (normalAt (p b - p a) t) (p z)) V.val x := by
  obtain ⟨u,side,xIn,xLargest⟩ := removable
  have gap := sub_pos.mpr (side a inside b outside)
  rw [← projection_sub] at gap
  obtain ⟨r,t,pos,normal⟩ := normalized_chart gap
  refine ⟨t,?_,xIn,?_⟩
  · rw [normal]
    exact strictSide_pos_smul side pos
  · intro z zIn zx
    rw [normal]
    change projection (r • u) (p z) < projection (r • u) (p x)
    have scaling (q : Point) : projection (r • u) q = r * projection u q := by
      simp only [projection,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [scaling,scaling]
    exact mul_lt_mul_of_pos_left (xLargest z zIn zx) pos

private theorem comparisons_open {p : Fin 33 → Point} (d : Point)
    (checks : Finset (Fin 33)) (target : Fin 33) :
    IsOpen {s : ℝ | ∀ z ∈ checks, projection (normalAt d s) (p z) <
      projection (normalAt d s) (p target)} := by
  have eq : {s : ℝ | ∀ z ∈ checks, projection (normalAt d s) (p z) <
        projection (normalAt d s) (p target)} =
      ⋂ z ∈ checks, {s : ℝ | projection (normalAt d s) (p z) <
        projection (normalAt d s) (p target)} := by ext s; simp
  rw [eq]
  apply isOpen_biInter_finset
  intro z _
  apply isOpen_lt <;> simp only [projection_normalAt] <;> fun_prop

private theorem strict_after_tie {d x y : Point} {s t : ℝ}
    (tie : projection (normalAt d s) x = projection (normalAt d s) y)
    (steeper : projection (quarterTurn d) x < projection (quarterTurn d) y) (st : s < t) :
    projection (normalAt d t) x < projection (normalAt d t) y := by
  simp only [projection_normalAt] at tie ⊢
  have positive := mul_pos (sub_pos.mpr st) (sub_pos.mpr steeper)
  linarith only [tie,positive]

private theorem strict_before_tie {d x y : Point} {s t : ℝ}
    (tie : projection (normalAt d s) x = projection (normalAt d s) y)
    (steeper : projection (quarterTurn d) x < projection (quarterTurn d) y) (ts : t < s) :
    projection (normalAt d t) y < projection (normalAt d t) x := by
  simp only [projection_normalAt] at tie ⊢
  have positive := mul_pos (sub_pos.mpr ts) (sub_pos.mpr steeper)
  linarith only [tie,positive]

private theorem parameter_near {l s r : ℝ} {domain : Set ℝ} (openDomain : IsOpen domain) (atS : s ∈ domain)
    (ls : l < s) (sr : s < r) :
    (∃ t ∈ Set.Ioo l s, t ∈ domain) ∧ (∃ t ∈ Set.Ioo s r, t ∈ domain) := by
  obtain ⟨e,pos,inside⟩ := Metric.isOpen_iff.mp openDomain s atS
  constructor
  · let gap := min e (s-l)
    have positive : 0 < gap := lt_min pos (sub_pos.mpr ls)
    have left : gap ≤ s-l := min_le_right _ _
    have near : gap ≤ e := min_le_left _ _
    refine ⟨s-gap/2,⟨by linarith,by linarith⟩, inside ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_sub_lt_iff]
    constructor <;> linarith
  · let gap := min e (r-s)
    have positive : 0 < gap := lt_min pos (sub_pos.mpr sr)
    have right : gap ≤ r-s := min_le_right _ _
    have near : gap ≤ e := min_le_left _ _
    refine ⟨s+gap/2,⟨by linarith,by linarith⟩, inside ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_sub_lt_iff]
    constructor <;> linarith

private theorem strict_maximum_near_switch {p : Fin 33 → Point} {V : LargeSide} {d : Point}
    {x b : Fin 33} (hx : x ∈ V.val) {l s r : ℝ} (ls : l < s) (sr : s < r)
    (left : StrictSide p (normalAt d l) V.val) (right : StrictSide p (normalAt d r) V.val)
    (tie : projection (normalAt d s) (p x) = projection (normalAt d s) (p b))
    (slopeDiff : projection (quarterTurn d) (p x) ≠ projection (quarterTurn d) (p b))
    (strict : ∀ z ∈ V.val, z ≠ b → z ≠ x → projection (normalAt d s) (p z) <
      projection (normalAt d s) (p b)) : Removable p V x := by
  let checks := (V.val.erase x).erase b
  have hit : s ∈ {t : ℝ | ∀ z ∈ checks, projection (normalAt d t) (p z) <
      projection (normalAt d t) (p x)} := by
    intro z hz
    obtain ⟨zb,rest⟩ := Finset.mem_erase.mp (show z ∈ (V.val.erase x).erase b from hz)
    obtain ⟨zx,mem⟩ := Finset.mem_erase.mp rest
    rw [tie]
    exact strict z mem zb zx
  have near := parameter_near (comparisons_open d checks x) hit ls sr
  have atWinner (t : ℝ) (lt : l < t) (tr : t < r)
      (others : ∀ z ∈ checks, projection (normalAt d t) (p z) < projection (normalAt d t) (p x))
      (atB : projection (normalAt d t) (p b) < projection (normalAt d t) (p x)) : Removable p V x := by
    refine ⟨_,strict_side_between lt.le tr.le left right,hx,?_⟩
    intro z hz zx
    by_cases zb : z = b
    · subst z
      exact atB
    exact others z (Finset.mem_erase.mpr ⟨zb,Finset.mem_erase.mpr ⟨zx,hz⟩⟩)
  rcases lt_or_gt_of_ne slopeDiff with low | high
  · obtain ⟨t,ht,others⟩ := near.1
    exact atWinner t ht.1 (ht.2.trans sr) others (strict_before_tie tie low ht.2)
  · obtain ⟨t,ht,others⟩ := near.2
    exact atWinner t (ls.trans ht.1) ht.2 others (strict_after_tie tie.symm high ht.1)

private theorem earlier_upper_edge {p : Fin 33 → Point} {V : LargeSide} {d : Point}
    (nonzero : d ≠ (0,0))
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    {a b : Fin 33} (ab : a ≠ b) {l r : ℝ} (lr : l < r)
    (left : StrictSide p (normalAt d l) V.val) (right : StrictSide p (normalAt d r) V.val)
    (aMax : IsStrictMaximum (fun z => projection (normalAt d l) (p z)) V.val a)
    (bMax : IsStrictMaximum (fun z => projection (normalAt d r) (p z)) V.val b) :
    ∃ x u, x ≠ b ∧ Removable p V x ∧ StrictSide p (normalAt d u) V.val ∧
      projection (normalAt d u) (p x) = projection (normalAt d u) (p b) ∧
      ∀ w ∈ V.val, w ≠ b → w ≠ x → projection (normalAt d u) (p w) < projection (normalAt d u) (p b) := by
  let base (z : Fin 33) := projection d (p z)
  let slope (z : Fin 33) := projection (quarterTurn d) (p z)
  have score (s : ℝ) (z : Fin 33) : affineScore base slope s z = projection (normalAt d s) (p z) :=
    (projection_normalAt d (p z) s).symm
  have aAff : IsStrictMaximum (affineScore base slope l) V.val a := by simpa only [IsStrictMaximum,score] using aMax
  have bAff : IsStrictMaximum (affineScore base slope r) V.val b := by simpa only [IsStrictMaximum,score] using bMax
  obtain ⟨u,hu,x,hx,xbSlope,tie,maximal⟩ := preceding_maximum_switch base slope lr ab aAff bAff
  simp only [score] at tie maximal
  have xb : x ≠ b := fun eq => (lt_irrefl _) (eq ▸ xbSlope)
  have below (w : Fin 33) (hw : w ∈ V.val) (wb : w ≠ b) (wx : w ≠ x) :
      projection (normalAt d u) (p w) < projection (normalAt d u) (p b) := by
    apply lt_of_le_of_ne (maximal w hw)
    intro equal
    exact general b x w xb.symm wb.symm wx.symm
      (orient_eq_zero_of_projection_equal (normalAt_nonzero nonzero u) tie.symm equal.symm)
  exact ⟨x,u,xb,strict_maximum_near_switch hx hu.1 hu.2 left right tie (ne_of_lt xbSlope) below,
    strict_side_between hu.1.le hu.2.le left right,tie,below⟩

private theorem corner_switches {p : Fin 33 → Point} (V : LargeSide) {d : Point}
    (nonzero : d ≠ (0,0)) (inj : Function.Injective p)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    {a b c : Fin 33} (ab : a ≠ b) (bc : b ≠ c)
    {l t r : ℝ} (lt : l < t) (tr : t < r)
    (left : StrictSide p (normalAt d l) V.val) (right : StrictSide p (normalAt d r) V.val)
    (aMax : IsStrictMaximum (fun z => projection (normalAt d l) (p z)) V.val a)
    (bMax : IsStrictMaximum (fun z => projection (normalAt d t) (p z)) V.val b)
    (cMax : IsStrictMaximum (fun z => projection (normalAt d r) (p z)) V.val c) :
    ∃ x y : Fin 33, Removable p V x ∧ Removable p V b ∧ Removable p V y ∧
      ConsecutiveCorners (p '' (↑V.val : Set (Fin 33))) (p x) (p b) (p y) := by
  classical
  let base (z : Fin 33) := projection d (p z)
  let slope (z : Fin 33) := projection (quarterTurn d) (p z)
  have score (s : ℝ) (z : Fin 33) : affineScore base slope s z = projection (normalAt d s) (p z) :=
    (projection_normalAt d (p z) s).symm
  have aAff : IsStrictMaximum (affineScore base slope l) V.val a := by simpa only [IsStrictMaximum,score] using aMax
  have bAff : IsStrictMaximum (affineScore base slope t) V.val b := by simpa only [IsStrictMaximum,score] using bMax
  have cAff : IsStrictMaximum (affineScore base slope r) V.val c := by simpa only [IsStrictMaximum,score] using cMax
  obtain ⟨u,hu,x,hx,xbSlope,tieX,maxX⟩ := preceding_maximum_switch base slope lt ab aAff bAff
  obtain ⟨v,hv,y,hy,bySlope,tieY,maxY⟩ := subsequent_maximum_switch base slope tr bc bAff cAff
  simp only [score] at tieX tieY maxX maxY
  have xb : x ≠ b := fun eq => (lt_irrefl _) (eq ▸ xbSlope)
  have by' : b ≠ y := fun eq => (lt_irrefl _) (eq ▸ bySlope)
  have xy : x ≠ y := fun eq => (lt_asymm xbSlope) (eq.symm ▸ bySlope)
  have strictly_below {s : ℝ} {z : Fin 33} (zb : z ≠ b)
      (tie : projection (normalAt d s) (p z) = projection (normalAt d s) (p b))
      (maximal : ∀ a ∈ V.val, projection (normalAt d s) (p a) ≤ projection (normalAt d s) (p b))
      {w : Fin 33} (inV : w ∈ V.val) (wb : w ≠ b) (wz : w ≠ z) :
      projection (normalAt d s) (p w) < projection (normalAt d s) (p b) := by
    apply lt_of_le_of_ne (maximal w inV)
    intro equal
    exact general b z w zb.symm wb.symm wz.symm
      (orient_eq_zero_of_projection_equal (normalAt_nonzero nonzero s) tie.symm equal.symm)
  have atMiddle := strict_side_between lt.le tr.le left right
  refine ⟨x,y,?_,⟨_,atMiddle,bMax⟩,?_,?_⟩
  · exact strict_maximum_near_switch hx hu.1 (hu.2.trans tr) left right tieX
      (ne_of_lt xbSlope) (fun _ mem wb wx => strictly_below xb tieX maxX mem wb wx)
  · exact strict_maximum_near_switch hy (lt.trans hv.1) hv.2 left right tieY
      (ne_of_gt bySlope) (fun _ mem wb wy => strictly_below by'.symm tieY maxY mem wb wy)
  · refine ⟨⟨x,hx,rfl⟩,⟨b,bMax.1,rfl⟩,⟨y,hy,rfl⟩,
      fun eq => xb (inj eq),fun eq => xy (inj eq),fun eq => by' (inj eq),?_,?_⟩
    · rintro _ ⟨w,hw,rfl⟩ wx wb
      apply turn_at_switch nonzero tieX xbSlope
      rw [tieX]
      exact strictly_below xb tieX maxX hw (fun eq => wb (congrArg p eq)) (fun eq => wx (congrArg p eq))
    · rintro _ ⟨w,hw,rfl⟩ wb wy
      exact turn_at_switch nonzero tieY.symm bySlope (strictly_below by'.symm tieY maxY hw
        (fun eq => wb (congrArg p eq)) (fun eq => wy (congrArg p eq)))

theorem three_removable_imply_consecutive {p : Fin 33 → Point} (V : LargeSide)
    (inj : Function.Injective p)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    {a b c : Fin 33} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (aRem : Removable p V a) (bRem : Removable p V b) (cRem : Removable p V c) :
    ∃ x y z : Fin 33, Removable p V x ∧ Removable p V y ∧ Removable p V z ∧
      ConsecutiveCorners (p '' (↑V.val : Set (Fin 33))) (p x) (p y) (p z) := by
  classical
  have nonempty : V.val.Nonempty := Finset.card_pos.mp (by rw [V.property]; decide)
  obtain ⟨i,inside⟩ := nonempty
  have existsOutside : ∃ j, j ∉ V.val := by
    by_contra! all
    have eq := Finset.eq_univ_of_forall all
    have card := V.property
    rw [eq,Finset.card_univ,Fintype.card_fin] at card
    omega
  obtain ⟨j,outside⟩ := existsOutside
  let d := p j - p i
  have nz : d ≠ (0,0) := fun zero => outside (inj (sub_eq_zero.mp zero) ▸ inside)
  obtain ⟨ta,sa,ma⟩ := max_at_normalChart inside outside aRem
  obtain ⟨tb,sb,mb⟩ := max_at_normalChart inside outside bRem
  obtain ⟨tc,sc,mc⟩ := max_at_normalChart inside outside cRem
  have diff {x y : Fin 33} {s t : ℝ} (xy : x ≠ y)
      (mx : IsStrictMaximum (fun z => projection (normalAt d s) (p z)) V.val x)
      (my : IsStrictMaximum (fun z => projection (normalAt d t) (p z)) V.val y) : s ≠ t := by
    rintro rfl
    exact (lt_asymm (mx.2 y my.1 xy.symm)) (my.2 x mx.1 xy)
  have go {x y z : Fin 33} (xy : x ≠ y) (yz : y ≠ z) {s t u : ℝ} (st : s < t) (tu : t < u)
      (sideS : StrictSide p (normalAt d s) V.val) (sideU : StrictSide p (normalAt d u) V.val)
      (mx : IsStrictMaximum (fun v => projection (normalAt d s) (p v)) V.val x)
      (my : IsStrictMaximum (fun v => projection (normalAt d t) (p v)) V.val y)
      (mz : IsStrictMaximum (fun v => projection (normalAt d u) (p v)) V.val z) :
      ∃ a b c : Fin 33, Removable p V a ∧ Removable p V b ∧ Removable p V c ∧
        ConsecutiveCorners (p '' (↑V.val : Set (Fin 33))) (p a) (p b) (p c) := by
    obtain ⟨a,c,ha,hb,hc,corners⟩ := corner_switches V nz inj general xy yz st tu sideS sideU mx my mz
    exact ⟨a,y,c,ha,hb,hc,corners⟩
  rcases lt_or_gt_of_ne (diff ab ma mb) with ta_lt_tb | tb_lt_ta
  · rcases lt_or_gt_of_ne (diff bc mb mc) with tb_lt_tc | tc_lt_tb
    · exact go ab bc ta_lt_tb tb_lt_tc sa sc ma mb mc
    rcases lt_or_gt_of_ne (diff ac ma mc) with ta_lt_tc | tc_lt_ta
    · exact go ac bc.symm ta_lt_tc tc_lt_tb sa sb ma mc mb
    exact go ac.symm ab tc_lt_ta ta_lt_tb sc sb mc ma mb
  · rcases lt_or_gt_of_ne (diff ac ma mc) with ta_lt_tc | tc_lt_ta
    · exact go ab.symm ac tb_lt_ta ta_lt_tc sb sc mb ma mc
    rcases lt_or_gt_of_ne (diff bc mb mc) with tb_lt_tc | tc_lt_tb
    · exact go bc ac.symm tb_lt_tc tc_lt_ta sb sa mb mc ma
    exact go bc.symm ab.symm tc_lt_tb tb_lt_ta sc sa mc mb ma

theorem image_erase_of_injective {p : Fin 33 → Point} (inj : Function.Injective p)
    (S : Finset (Fin 33)) (a : Fin 33) :
    p '' (↑(S.erase a) : Set (Fin 33)) = p '' (↑S : Set (Fin 33)) \ {p a} := by
  ext q
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact ⟨⟨i,mem,rfl⟩,fun eq => ne (inj eq)⟩
  · rintro ⟨⟨i,hi,rfl⟩,ne⟩
    exact ⟨i,Finset.mem_erase.mpr ⟨fun eq => ne (congrArg p eq),hi⟩,rfl⟩

theorem at_most_two_removable {p : Fin 33 → Point} (V : LargeSide)
    (inj : Function.Injective p)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (noSmall : ∀ (U : SmallSide) u, StrictSide p u U.val →
      ¬ HasConvexHexagon (p '' (↑U.val : Set (Fin 33)))) :
    ∀ a b c, Removable p V a → Removable p V b → Removable p V c →
      a = b ∨ a = c ∨ b = c := by
  classical
  intro a b c aRem bRem cRem
  by_contra! distinct
  obtain ⟨x,y,z,xRem,yRem,zRem,corners⟩ := three_removable_imply_consecutive V inj general
    distinct.1 distinct.2.1 distinct.2.2 aRem bRem cRem
  let S := V.val.image p
  have card : S.card = 17 := (Finset.card_image_of_injective _ inj).trans V.property
  have range : (↑S : Set Point) = p '' (↑V.val : Set (Fin 33)) := by
    ext q
    exact Finset.mem_image
  have gp : ES8Final.GeneralPosition S := by
    intro a ha b hb c hc ab bc ac
    obtain ⟨a',_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b',_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c',_,rfl⟩ := Finset.mem_image.mp hc
    exact general a' b' c' (fun eq => ab (congrArg p eq)) (fun eq => ac (congrArg p eq))
      (fun eq => bc (congrArg p eq))
  rw [← range] at corners
  have noRemoval {w : Fin 33} (rem : Removable p V w) : ¬ HasConvexHexagon ((↑S : Set Point) \ {p w}) := by
    obtain ⟨U,equal,pair⟩ := small_side_of_removable rem
    obtain ⟨u,side,_⟩ := (mem_cutPairs (p := p) (s := (U,V))).mp pair
    simpa only [equal, image_erase_of_injective inj, ← range] using noSmall U u side
  rcases some_consecutive_corner_can_be_deleted S card gp corners with found | found | found
  · exact noRemoval xRem found
  · exact noRemoval yRem found
  · exact noRemoval zRem found

theorem tie_of_two_removable {p : Fin 33 → Point} (V : LargeSide)
    (inj : Function.Injective p)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (noSmall : ∀ (U : SmallSide) u, StrictSide p u U.val →
      ¬ HasConvexHexagon (p '' (↑U.val : Set (Fin 33))))
    {a b : Fin 33} (ab : a ≠ b) (aRem : Removable p V a) (bRem : Removable p V b) :
    ∃ u, StrictSide p u V.val ∧ projection u (p a) = projection u (p b) ∧
      ∀ x ∈ V.val, x ≠ a → x ≠ b → projection u (p x) < projection u (p a) := by
  classical
  have nonempty : V.val.Nonempty := Finset.card_pos.mp (by rw [V.property]; decide)
  obtain ⟨i,inside⟩ := nonempty
  have existsOutside : ∃ j, j ∉ V.val := by
    by_contra! all
    have eq := Finset.eq_univ_of_forall all
    have card := V.property
    rw [eq,Finset.card_univ,Fintype.card_fin] at card
    omega
  obtain ⟨j,outside⟩ := existsOutside
  let d := p j - p i
  have nz : d ≠ (0,0) := fun zero => outside (inj (sub_eq_zero.mp zero) ▸ inside)
  obtain ⟨ta,sa,ma⟩ := max_at_normalChart inside outside aRem
  obtain ⟨tb,sb,mb⟩ := max_at_normalChart inside outside bRem
  have diff : ta ≠ tb := by
    intro eq
    rw [eq] at ma
    exact (lt_asymm (ma.2 b mb.1 ab.symm)) (mb.2 a ma.1 ab)
  rcases lt_or_gt_of_ne diff with earlier | later
  · obtain ⟨x,u,xb,xRem,side,tie,below⟩ := earlier_upper_edge nz general ab earlier sa sb ma mb
    have xa : x = a := (at_most_two_removable V inj general noSmall x a b xRem aRem bRem).resolve_right
      (fun other => other.elim xb ab)
    subst x
    refine ⟨_,side,tie,fun w hw wa wb => ?_⟩
    rw [tie]
    exact below w hw wb wa
  · obtain ⟨x,u,xa,xRem,side,tie,below⟩ := earlier_upper_edge nz general ab.symm later sb sa mb ma
    have xb : x = b := (at_most_two_removable V inj general noSmall x b a xRem bRem aRem).resolve_right
      (fun other => other.elim xa ab.symm)
    subst x
    exact ⟨_,side,tie.symm,below⟩

end ES79.Balanced
