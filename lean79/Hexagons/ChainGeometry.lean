import Hexagons.Geometry
import Chains
import PathEncoding

/-! The cup and cap path variables used by the finite hexagon encodings. -/
namespace ES79.Hexagons

open ES8Geometry ES8BalancedGeometry ES8ActualRanks ES8BaekGeometry ES8BoundaryGeometry
open ES79.PathEncoding

theorem hasNGon_hexagon {n : Nat} (c : Configuration n)
    (polygon : (colorConfig c.cup true).HasNGon 6 (Finset.range n)) :
    HasConvexHexagon (Set.range c.point) := by
  obtain ⟨xs,ys,gon,xi,yi⟩ := polygon
  let k := xs.length-2
  let l := ys.length-2
  have hx : xs.length = k+2 := by have := gon.1.1; dsimp [k]; omega
  have hy : ys.length = l+2 := by have := gon.1.2.2.1; dsimp [l]; omega
  let polygon := boundaryOfGon c xs ys k l hx hy xi yi gon.1
  refine ⟨polygon.finite, ?_, ?_, ?_⟩
  · rw [polygon.card]
    have := gon.2
    omega
  · rw [polygon.finite_coe]
    exact boundaryOfGon_inside c xs ys k l hx hy xi yi gon.1
  · rw [polygon.finite_coe]
    exact boundary_convex_position polygon

theorem path_as_chain {turn : Turn} {color : Bool} {a i j len : Nat}
    (path : Path turn color a i j len) :
    ∃ middle, let word := a :: (middle ++ [i,j])
      Chain turn color word ∧ word.length = len ∧
        (∀ label ∈ word, label ≤ j) := by
  induction path with
  | @base i j ai ij sign =>
    refine ⟨[], ?_, rfl, ?_⟩
    · exact Config.Cup.cons3.mpr ⟨ai, sign, Config.Cup.pair.mpr ij⟩
    · intro label mem
      simp at mem
      rcases mem with rfl | rfl | rfl <;> omega
  | @step i j b len earlier jb sign ih =>
    obtain ⟨middle,chain,length,within⟩ := ih
    refine ⟨middle ++ [i], ?_, ?_, ?_⟩
    · rw [List.append_assoc]
      change Chain turn color ((a :: middle) ++ [i,j,b])
      apply Config.Cup.append_cons3.mpr
      exact ⟨chain, sign, Config.Cup.pair.mpr jb⟩
    · change (a :: (middle ++ [i,j])).length = len at length
      simp only [List.length_cons, List.length_append, List.length_nil] at length ⊢
      omega
    · intro label mem
      have select : label ∈ a :: (middle ++ [i,j]) ∨ label = b := by
        simpa [List.mem_append, or_assoc] using mem
      rcases select with was | rfl
      · exact (within label was).trans jb.le
      · exact le_rfl

theorem path_cap {n : Nat} {turn : Turn} {a i j : Nat} (bound : j < n)
    (path : Path turn false a i j 5) :
    (colorConfig turn true).HasNCap 5 (Finset.range n) := by
  obtain ⟨middle, chain, length, within⟩ := path_as_chain path
  exact chainOn_cap.mp ⟨_, chain, length, fun point member =>
    Finset.mem_range.mpr ((within point member).trans_lt bound)⟩

theorem joined_paths_hexagon {n : Nat} {turn : Turn} {a b i j cup cap : Nat}
    (cupPath : Path turn true a i b cup) (capPath : Path turn false a j b cap)
    (length : cup + cap = 8) (bound : b < n) :
    (colorConfig turn true).HasNGon 6 (Finset.range n) := by
  obtain ⟨xs,cupChain,cupLength,cupWithin⟩ := path_as_chain cupPath
  obtain ⟨ys,capChain,capLength,capWithin⟩ := path_as_chain capPath
  let cw := a :: (xs ++ [i,b])
  let dw := a :: (ys ++ [j,b])
  have enoughCup : 2 ≤ cw.length := by simp [cw]
  have enoughCap : 2 ≤ dw.length := by simp [dw]
  have sameLast : dw.getLast? = cw.getLast? := by simp [cw,dw]
  refine ⟨dw,cw,⟨⟨enoughCap,(false_cup_iff_cap _ _).mp capChain,enoughCup,cupChain,rfl,sameLast⟩,
    ?_⟩,?_,?_⟩
  · change (a :: (ys ++ [j,b])).length + (a :: (xs ++ [i,b])).length = 6+2
    rw [capLength,cupLength]
    omega
  · exact fun v hv => Finset.mem_range.mpr ((capWithin v hv).trans_lt bound)
  · exact fun v hv => Finset.mem_range.mpr ((cupWithin v hv).trans_lt bound)

theorem monochromatic_path_hexagon {n : Nat} {turn : Turn} {color : Bool} {a i b : Nat}
    (path : Path turn color a i b 6) (bound : b < n) :
    (colorConfig turn true).HasNGon 6 (Finset.range n) := by
  obtain ⟨middle, chain, length, within⟩ := path_as_chain path
  let word := a :: (middle ++ [i,b])
  have ordered : a < b := List.rel_of_pairwise_cons chain.1.pairwise (by simp)
  have inWord : word.In (Finset.range n) := fun v mem =>
    Finset.mem_range.mpr ((within v mem).trans_lt bound)
  have inEndpoints : [a,b].In (Finset.range n) := by
    intro v mem
    simp at mem
    rcases mem with rfl | rfl
    · exact Finset.mem_range.mpr (ordered.trans bound)
    · exact Finset.mem_range.mpr bound
  have enough : 2 ≤ word.length := by
    change 2 ≤ (a :: (middle ++ [i,b])).length
    rw [length]
    decide
  have two : 2 ≤ [a,b].length := Nat.le_refl 2
  cases color
  · refine ⟨word,[a,b],⟨⟨enough,(false_cup_iff_cap _ _).mp chain,two,
      Config.Cup.pair.mpr ordered,rfl,by simp [word]⟩,?_⟩,inWord,inEndpoints⟩
    simp [word, length]
  · refine ⟨[a,b],word,⟨⟨two,Config.Cap.pair.mpr ordered,enough,chain,rfl,by simp [word]⟩,
      ?_⟩,inEndpoints,inWord⟩
    simp [word, length]

end ES79.Hexagons
