import Hexagons.ConsecutiveCorners
import Chains

/-! Real-plane reductions used by the finite hexagon searches. -/
namespace ES79.Hexagons

open ES8Geometry ES8BalancedGeometry ES8Projective ES8CoordinateMaps ES8ActualRanks

theorem ordered_projective_chart {n : Nat} (p : Fin n → Point) (positive : ∀ i, 0 < (p i).1)
    (radial : ∀ i j, i ≠ j → orient (0,0) (p i) (p j) ≠ 0)
    (general : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient (p i) (p j) (p k) ≠ 0) :
    ∃ (chart : Configuration n) (e : Fin n ≃ Fin n), ∀ i, chart.point i = project (p (e i)) := by
  have injective : Function.Injective (fun i => (project (p i)).1) := by
    intro i j same
    change (project (p i)).1 = (project (p j)).1 at same
    by_contra different
    apply radial i j different
    rw [ES7ProjectiveTransfer.radial_identity _ _ (ne_of_gt (positive i))
      (ne_of_gt (positive j)),same,sub_self,mul_zero]
  have noncollinear (i j k : Fin n) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
      orient (project (p i)) (project (p j)) (project (p k)) ≠ 0 := by
    rw [project_orient _ _ _ (ne_of_gt (positive i)) (ne_of_gt (positive j)) (ne_of_gt (positive k))]
    exact div_ne_zero (neg_ne_zero.mpr (general i j k ij jk ik))
      (ne_of_gt (mul_pos (mul_pos (positive i) (positive j)) (positive k)))
  have existsChart := ordered_configuration (fun i => project (p i)) injective noncollinear
  have card : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [card] at existsChart
  exact existsChart

theorem chart_hexagon_pullback {n : Nat} (p : Fin n → Point) (positive : ∀ i, 0 < (p i).1)
    (chart : Configuration n) (e : Fin n ≃ Fin n)
    (coordinates : ∀ i, chart.point i = project (p (e i)))
    (found : HasConvexHexagon (Set.range chart.point)) : HasConvexHexagon (Set.range p) := by
  have inside : Set.range chart.point ⊆ project '' Set.range p := by
    rintro x ⟨i,rfl⟩
    exact ⟨p (e i), ⟨e i,rfl⟩, (coordinates i).symm⟩
  have domain : Set.range p ⊆ {x : Point | 0 < x.1} := by
    rintro x ⟨i,rfl⟩
    exact positive i
  have hull : MapsHull project (Set.range p) := by
    intro A hA x hx hin
    exact project_mapsHull A (hA.trans domain) x (domain hx) hin
  exact hexagon_pullback project (Set.range p) (project_injective.mono domain) hull
    (hasHexagon_mono inside found)

theorem chart_cap_to_hexagon {n : Nat} (p : Fin n → Point) (positive : ∀ i, 0 < (p i).1)
    (chart : Configuration n) (e : Fin n ≃ Fin n)
    (coordinates : ∀ i, chart.point i = project (p (e i)))
    {vertices : Finset Nat} (bounded : vertices ⊆ Finset.range n)
    (chain : ChainOn chart.cup false 5 vertices)
    (S : Set Point) (root : (0,0) ∈ S)
    (inside : ∀ i : Fin n, i.val ∈ vertices → p (e i) ∈ S) : HasConvexHexagon S := by
  obtain ⟨word,⟨cap,size⟩,inWord⟩ := chainOn_cap.mp chain
  have labels (i : Nat) (hi : i ∈ word) : i < n :=
    Finset.mem_range.mp (bounded (inWord i hi))
  let index (i : Fin 5) : Fin n :=
    ⟨word.get ⟨i.val,by omega⟩, labels _ (word.get_mem _)⟩
  have indexOrder : StrictMono index := by
    intro i j ij
    exact cap.1.pairwise.rel_get_of_lt ij
  have atPoint (i : Fin 5) :
      ES8BaekGeometry.pointAt chart (word.get ⟨i.val,by omega⟩) = project (p (e (index i))) := by
    rw [ES8BaekGeometry.pointAt_eq chart _ (index i).isLt]
    exact coordinates (index i)
  refine root_cap_hexagon (fun i => p (e (index i))) (fun i => positive _) ?_ ?_ S root ?_
  · intro i j ij
    simpa only [coordinates] using chart.xOrder (indexOrder ij)
  · intro i j k ij jk
    have ordered := ES8BaekGeometry.cap_list_all chart word
      (fun t ht => bounded (inWord t ht)) cap
      _ (word.get_mem ⟨i.val,by omega⟩) _ (word.get_mem ⟨j.val,by omega⟩)
      _ (word.get_mem ⟨k.val,by omega⟩) (indexOrder ij) (indexOrder jk)
    simpa only [atPoint] using ordered
  · intro i
    exact inside (index i) (inWord _ (word.get_mem _))

end ES79.Hexagons
