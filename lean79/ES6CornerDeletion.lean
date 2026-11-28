import Hexagons.CornerCertificate
import Hexagons.ProjectiveCertificate

/-! At least one of three consecutive hull corners can be removed while
retaining a hexagon on seventeen points. -/
namespace ES79.Hexagons

open ES8Geometry

theorem some_consecutive_corner_can_be_deleted
    (S : Finset Point) (card : S.card = 17) (general : ES8Final.GeneralPosition S)
    {a b c : Point} (corners : ConsecutiveCorners (↑S : Set Point) a b c) :
    HasConvexHexagon ((↑S : Set Point) \ {a}) ∨
      HasConvexHexagon ((↑S : Set Point) \ {b}) ∨
      HasConvexHexagon ((↑S : Set Point) \ {c}) :=
  delete_corner_of_chart_exclusion
    (corner_chart_exclusion sixteen_projective_exclusion sixteen_corner_exclusion)
    S card general corners

#print axioms some_consecutive_corner_can_be_deleted

end ES79.Hexagons
