import Hexagons.ProjectiveCertificate
import Hexagons.SeventeenReduction

/-! The seventeen-point hexagon theorem via a projective chart. -/
namespace ES79.Hexagons

open ES8Geometry

/-- The upper bound in the theorem of Szekeres and Peters. -/
theorem hexagon_on_seventeen (S : Finset Point) (card : S.card = 17)
    (general : ES8Final.GeneralPosition S) : HasConvexHexagon (↑S : Set Point) :=
  hexagon_on_seventeen_of_chart_exclusion sixteen_projective_exclusion S card general

#print axioms hexagon_on_seventeen

end ES79.Hexagons
