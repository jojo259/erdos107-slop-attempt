import ExchangeProof
import ES7FinalVerified

namespace ES79

open ES8Geometry ES7Geometry

/-- Every set of at least 79 real planar points in general position contains a convex heptagon. -/
theorem es7_le_79 (S : Finset Point) (generalPosition : ES7Final.GeneralPosition S)
    (size : 79 ≤ S.card) : HasConvexHeptagon (↑S : Set Point) :=
  es7_le_79_of_capacities ES7CapacityStage.restricted25 ES7FinalVerified.balanced49
    S generalPosition size

#print axioms es7_le_79

end ES79
