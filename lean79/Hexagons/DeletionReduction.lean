import Hexagons.RootChart
import Hexagons.ChainGeometry

/-! Three compulsory consecutive corners give a sixteen-point chart in
which every five-cap has both extreme abscissae as endpoints. -/
namespace ES79.Hexagons

open ES8Geometry ES8BalancedGeometry ES8Projective ES8ActualRanks

def BothEndpointsCompulsory (chart : Configuration 16) : Prop :=
  ∀ vertices : Finset Nat, vertices ⊆ Finset.range 16 →
    ChainOn chart.cup false 5 vertices → 0 ∈ vertices ∧ 15 ∈ vertices

theorem chart_of_compulsory_corners (S : Finset Point) (size : S.card = 17)
    (general : ES8Final.GeneralPosition S) {a b c : Point}
    (corners : ConsecutiveCorners (↑S : Set Point) a b c)
    (noA : ¬ HasConvexHexagon ((↑S : Set Point) \ {a}))
    (noB : ¬ HasConvexHexagon ((↑S : Set Point) \ {b}))
    (noC : ¬ HasConvexHexagon ((↑S : Set Point) \ {c})) :
    ∃ chart : Configuration 16, ¬ HasConvexHexagon (Set.range chart.point) ∧
      BothEndpointsCompulsory chart := by
  classical
  let U := S.erase b
  have card : U.card = 16 := by
    change (S.erase b).card = 16
    rw [Finset.card_erase_of_mem corners.b_in, size]
  let number : Fin 16 ≃ U := (Fintype.equivFinOfCardEq (by simpa using card)).symm
  let q (i : Fin 16) : Point := (number i).val
  let wedge := cornerCoordinates a b c
  let p (i : Fin 16) := wedge (q i)
  have inS (i : Fin 16) : q i ∈ S := (Finset.mem_erase.mp (number i).property).2
  have different (i : Fin 16) : q i ≠ b := (Finset.mem_erase.mp (number i).property).1
  have distinct : Function.Injective q := fun _ _ eq => number.injective (Subtype.ext eq)
  have coeff : -2 * orient a b c ≠ 0 := by exact mul_ne_zero (by norm_num) (ne_of_gt corners.turn_pos)
  have pos (i : Fin 16) : 0 < (p i).1 :=
    corner_coordinates_positive corners (inS i) (different i)
  have projectiveGP (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
      orient (p i) (p j) (p k) ≠ 0 := by
    change orient (wedge (q i)) (wedge (q j)) (wedge (q k)) ≠ 0
    rw [corner_coordinates_orient]
    exact mul_ne_zero coeff (general _ (inS i) _ (inS j) _ (inS k)
      (fun eq => ij (distinct eq)) (fun eq => jk (distinct eq)) (fun eq => ik (distinct eq)))
  have radial (i j : Fin 16) (ij : i ≠ j) : orient (0,0) (p i) (p j) ≠ 0 := by
    change orient (0,0) (wedge (q i)) (wedge (q j)) ≠ 0
    rw [← corner_coordinates_origin a b c, corner_coordinates_orient]
    exact mul_ne_zero coeff (general b corners.b_in _ (inS i) _ (inS j)
      (different i).symm (fun eq => ij (distinct eq)) (different j).symm)
  obtain ⟨chart,e,coordinates⟩ := ordered_projective_chart p pos radial projectiveGP
  let source (i : Fin 16) := q (e i)
  have sourceIn (i : Fin 16) : source i ∈ S := inS (e i)
  have sourceNoB (i : Fin 16) : source i ≠ b := different (e i)
  have sourceInj : Function.Injective source := distinct.comp e.injective
  have chartAt (i : Fin 16) : chart.point i = project (wedge (source i)) := coordinates i
  let left : U := ⟨a,Finset.mem_erase.mpr ⟨corners.ab,corners.a_in⟩⟩
  let right : U := ⟨c,Finset.mem_erase.mpr ⟨corners.bc.symm,corners.c_in⟩⟩
  let iLeft : Fin 16 := e.symm (number.symm left)
  let iRight : Fin 16 := e.symm (number.symm right)
  have sourceLeft : source iLeft = a := by simp [source,q,iLeft,left]
  have sourceRight : source iRight = c := by simp [source,q,iRight,right]
  have abscissaLeft : (chart.point iLeft).1 = -1 := by
    rw [chartAt,sourceLeft]
    exact first_ray corners
  have abscissaRight : (chart.point iRight).1 = 1 := by
    rw [chartAt,sourceRight]
    exact last_ray corners
  have abscissa (i : Fin 16) : -1 ≤ (chart.point i).1 ∧ (chart.point i).1 ≤ 1 := by
    rw [chartAt]
    by_cases first : source i = a
    · rw [first,first_ray corners]; norm_num
    by_cases last : source i = c
    · rw [last,last_ray corners]; norm_num
    have inside := between_rays corners (sourceIn i) first (sourceNoB i) last
    exact ⟨inside.1.le,inside.2.le⟩
  have leftIndex : iLeft = 0 := by
    by_contra nonzero
    have h : (chart.point 0).1 < (chart.point iLeft).1 :=
      chart.xOrder (Fin.pos_iff_ne_zero.mpr nonzero)
    rw [abscissaLeft] at h
    exact (not_lt_of_ge (abscissa 0).1) h
  have rightIndex : iRight = 15 := by
    by_contra ne
    have bound : iRight < 15 := by
      have hi := iRight.isLt
      have differentVal : iRight.val ≠ 15 := fun eq => ne (Fin.ext eq)
      change iRight.val < 15
      omega
    have h : (chart.point iRight).1 < (chart.point 15).1 := chart.xOrder bound
    rw [abscissaRight] at h
    exact (not_lt_of_ge (abscissa 15).2) h
  have noMapped (x : Point) (no : ¬ HasConvexHexagon ((↑S : Set Point) \ {x})) :
      ¬ HasConvexHexagon (wedge '' ((↑S : Set Point) \ {x})) :=
    fun found => no (hexagon_pullback wedge _ (corner_coordinates_injective a b c
      (ne_of_gt corners.turn_pos)).injOn (corner_coordinates_mapsHull a b c _) found)
  refine ⟨chart, ?_, ?_⟩
  · intro existsHexagon
    apply noMapped b noB
    refine hasHexagon_mono ?_ (chart_hexagon_pullback p pos chart e coordinates existsHexagon)
    rintro x ⟨i,rfl⟩
    exact ⟨q i,⟨inS i,different i⟩,rfl⟩
  · intro vertices bounded cap
    constructor
    · by_contra absent
      apply noMapped a noA
      refine chart_cap_to_hexagon p pos chart e coordinates bounded cap _ ?_ ?_
      · exact ⟨b,⟨corners.b_in,corners.ab.symm⟩,corner_coordinates_origin a b c⟩
      · intro i mem
        refine ⟨source i,⟨sourceIn i,?_⟩,rfl⟩
        intro equal
        have label : i = iLeft := sourceInj (equal.trans sourceLeft.symm)
        rw [label,leftIndex] at mem
        exact absent mem
    · by_contra absent
      apply noMapped c noC
      refine chart_cap_to_hexagon p pos chart e coordinates bounded cap _ ?_ ?_
      · exact ⟨b,⟨corners.b_in,corners.bc⟩,corner_coordinates_origin a b c⟩
      · intro i mem
        refine ⟨source i,⟨sourceIn i,?_⟩,rfl⟩
        intro equal
        have label : i = iRight := sourceInj (equal.trans sourceRight.symm)
        rw [label,rightIndex] at mem
        exact absent mem

theorem spanning_cap_word (chart : Configuration 16)
    (compulsory : BothEndpointsCompulsory chart)
    (hasCap : ChainOn chart.cup false 5 (Finset.range 16)) :
    ∃ b c d : Nat, (colorConfig chart.cup true).Cap [0,b,c,d,15] ∧
      [0,b,c,d,15].In (Finset.range 16) := by
  obtain ⟨word,⟨cap,length⟩,inside⟩ := chainOn_cap.mp hasCap
  have bounded : word.toFinset ⊆ Finset.range 16 := fun i hi => inside i (List.mem_toFinset.mp hi)
  have restriction : ChainOn chart.cup false 5 word.toFinset :=
    ⟨word,(false_cup_iff_cap _ _).mpr cap,length,fun i hi => List.mem_toFinset.mpr hi⟩
  obtain ⟨left,right⟩ := compulsory word.toFinset bounded restriction
  have leftMem := List.mem_toFinset.mp left
  have rightMem := List.mem_toFinset.mp right
  obtain ⟨a,b,c,d,e,rfl⟩ := list_five word length
  have increasing := cap.1.pairwise
  have eBound : e < 16 := Finset.mem_range.mp (inside e (by simp))
  simp [List.pairwise_cons] at increasing
  simp at leftMem rightMem
  have aZero : a = 0 := by omega
  have eLast : e = 15 := by omega
  subst a
  subst e
  exact ⟨b,c,d,cap,inside⟩

theorem chord_above_of_compulsory_cap (chart : Configuration 16)
    (noHexagon : ¬ HasConvexHexagon (Set.range chart.point))
    (compulsory : BothEndpointsCompulsory chart)
    (hasCap : ChainOn chart.cup false 5 (Finset.range 16)) :
    ∀ i, 0 < i → i < 15 → chart.cup 0 i 15 = false := by
  obtain ⟨b,c,d,cap,inside⟩ := spanning_cap_word chart compulsory hasCap
  intro i iPos iBound
  cases turn : chart.cup 0 i 15 with
  | false => rfl
  | true =>
    exfalso
    have cup : (colorConfig chart.cup true).Cup [0,i,15] :=
      Config.Cup.cons3.mpr ⟨iPos,turn,Config.Cup.pair.mpr iBound⟩
    have cupInside : [0,i,15].In (Finset.range 16) := by
      intro j mem
      simp at mem
      apply Finset.mem_range.mpr
      rcases mem with rfl | rfl | rfl <;> omega
    have polygon : (colorConfig chart.cup true).HasNGon 6 (Finset.range 16) :=
      ⟨[0,b,c,d,15], [0,i,15], ⟨⟨(show 2 ≤ 5 by decide),cap,(show 2 ≤ 3 by decide),cup,rfl,rfl⟩,
        rfl⟩,inside,cupInside⟩
    exact noHexagon (hasNGon_hexagon chart polygon)

theorem delete_corner_of_chart_exclusion
    (exclusion : ∀ chart : Configuration 16, ¬ HasConvexHexagon (Set.range chart.point) →
      BothEndpointsCompulsory chart → False)
    (S : Finset Point) (size : S.card = 17) (general : ES8Final.GeneralPosition S)
    {a b c : Point} (corners : ConsecutiveCorners (↑S : Set Point) a b c) :
    HasConvexHexagon ((↑S : Set Point) \ {a}) ∨
      HasConvexHexagon ((↑S : Set Point) \ {b}) ∨
      HasConvexHexagon ((↑S : Set Point) \ {c}) := by
  by_contra failure
  have noA : ¬ HasConvexHexagon ((↑S : Set Point) \ {a}) := fun found => failure (.inl found)
  have noB : ¬ HasConvexHexagon ((↑S : Set Point) \ {b}) := fun found => failure (.inr (.inl found))
  have noC : ¬ HasConvexHexagon ((↑S : Set Point) \ {c}) := fun found => failure (.inr (.inr found))
  obtain ⟨chart,noHexagon,compulsory⟩ :=
    chart_of_compulsory_corners S size general corners noA noB noC
  exact exclusion chart noHexagon compulsory

end ES79.Hexagons
