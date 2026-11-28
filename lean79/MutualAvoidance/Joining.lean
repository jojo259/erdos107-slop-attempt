import Viewpoints.Polygons
import Alternating.Determinants

/-! The concatenated radial orders of two mutually avoiding chains
give a counterclockwise polygon order. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating

noncomputable def joinPoints (n : Nat) (a b : Nat → Point) (i : Nat) : Point :=
  if i < n then a i else b (i-n)

theorem positive_joinPoints {n m : Nat} {a b : Nat → Point}
    (aPos : CyclicPositive n a) (bPos : CyclicPositive m b)
    (aPairs : ∀ i j k, i < j → j < n → k < m → 0 < orient (a i) (a j) (b k))
    (bPairs : ∀ i j k, i < j → j < m → k < n → 0 < orient (b i) (b j) (a k)) :
    CyclicPositive (n+m) (joinPoints n a b) := by
  intro i j k ij jk km
  by_cases kn : k < n
  · simpa only [joinPoints,if_pos (ij.trans (jk.trans kn)),if_pos (jk.trans kn),if_pos kn] using
      aPos i j k ij jk kn
  by_cases jn : j < n
  · simpa only [joinPoints,if_pos (ij.trans jn),if_pos jn,if_neg kn] using
      aPairs i j (k-n) ij jn (by omega)
  by_cases iN : i < n
  · have turn := bPairs (j-n) (k-n) i (by omega) (by omega) iN
    rw [← orient_rotate (a i)] at turn
    simpa only [joinPoints,if_pos iN,if_neg jn,if_neg kn] using turn
  simpa only [joinPoints,if_neg iN,if_neg jn,if_neg kn] using
    bPos (i-n) (j-n) (k-n) (by omega) (by omega) (by omega)

theorem convex_of_joined_chains {n m : Nat} (size : n+m = 7) {a b : Nat → Point}
    (aPos : CyclicPositive n a) (bPos : CyclicPositive m b)
    (aPairs : ∀ i j k, i < j → j < n → k < m → 0 < orient (a i) (a j) (b k))
    (bPairs : ∀ i j k, i < j → j < m → k < n → 0 < orient (b i) (b j) (a k))
    (S : Set Point) (aIn : ∀ i, i < n → a i ∈ S) (bIn : ∀ i, i < m → b i ∈ S) :
    ES7Geometry.HasConvexHeptagon S := by
  have pos := positive_joinPoints aPos bPos aPairs bPairs
  rw [size] at pos
  apply ES7Geometry.heptagon_of_cyclic _ pos
  intro i iBound
  by_cases side : i < n
  · simpa [joinPoints,side] using aIn i side
  · simpa [joinPoints,side] using bIn (i-n) (by omega)

end ES79.MutualAvoidance
