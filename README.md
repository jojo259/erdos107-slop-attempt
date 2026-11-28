# Erdős Problem 107

AI agents produced the local Lean proofs, LaTeX manuscripts, and documentation. The repository owner is publishing the artifacts. The verification record lists the automated checks performed on them. [Verification record](RELEASE.md#verification-record)

A convex heptagon is a set of seven points in convex position. Other points of the configuration may lie inside it.

## Results

| Result | Lean | LaTeX | PDF |
| --- | --- | --- | --- |
| Every set of at least 79 points in general position contains a convex heptagon | [`ES79.es7_le_79`](lean79/ES7Bound79.lean) | [The 79-point bound](papers/es7-79.tex) | [PDF](papers/es7-79.pdf) |
| Nine pairwise alternating triangles with vertices in general position force a convex heptagon. Eight can avoid one | [Upper bound](lean79/AlternatingTriangles.lean) and [24-point example](lean79/Alternating/Example.lean) | [Alternating triangles](papers/alternating-triangles.tex) | [PDF](papers/alternating-triangles.pdf) |
| Every seventeen points in general position contain a convex hexagon, the known Szekeres–Peters theorem | [Seventeen-point theorem](lean79/ES6Seventeen.lean) | [Projective proof](papers/seventeen-hexagon.tex) | [PDF](papers/seventeen-hexagon.pdf) |
| From any three consecutive hull corners among seventeen points in general position, at least one can be deleted while retaining a convex hexagon | [Corner-deletion theorem](lean79/ES6CornerDeletion.lean) | [Consecutive hull corners](papers/consecutive-hull-corners.tex) | [PDF](papers/consecutive-hull-corners.pdf) |
| Every thirty-three points in general position contain a convex heptagon or admit a strict 16/17 cut with a hexagon on each side | [Balanced-cut theorem](lean79/ES7BalancedCut.lean) | [The 33-point split](papers/balanced-cut.tex) | [PDF](papers/balanced-cut.pdf) |
| A line through the first viewpoint separates the second from the point set. Under general position and the stated polygon exclusions, $\binom{n-1}{2}+1$ points suffice for a triangle visible from both viewpoints | [Two-viewpoint theorem](lean79/TwoViewpoints.lean) | [A triangle seen from two viewpoints](papers/two-viewpoints.tex) | [PDF](papers/two-viewpoints.pdf) |
| For a counterclockwise convex hexagon split into two consecutive triples, a seventh point on the positive side of all six within-triple secants directed in vertex order lies in the old hull or yields a convex heptagon, assuming general position | [Mixed hexagon insertion](lean79/MutualAvoidance/InsertionGeometry.lean) | [The nine-sign classification](papers/mixed-hexagon-insertion.tex) | [PDF](papers/mixed-hexagon-insertion.pdf) |
| Adding one point to two mutually avoiding sixteen-point halves forces a convex heptagon if the resulting set is in general position | [Mutually avoiding halves](lean79/MutuallyAvoidingHalves.lean) | [Common-ray proof](papers/mutually-avoiding-halves.tex) | [PDF](papers/mutually-avoiding-halves.pdf) |
| For two realizable 29-point order types, any four additions in general position force a convex heptagon. One has a heptagon-free 32-point extension | [Moving cores](lean79/MovingCore/README.md) | [Geometric clauses and exact witnesses](papers/moving-cores.tex) | [PDF](papers/moving-cores.pdf) |
| Realized integer sign tables admit the normalization and parity transfer used by the Left to Solve seventeen-point reduction | [Left to Solve normalization](lean79/LeftToSolveNormalization.lean) | [Projective normalization](papers/left-to-solve-normalization.tex) | [PDF](papers/left-to-solve-normalization.pdf) |

## Replay

Set up the pinned Lean toolchain, Mathlib, and Schroeder’s upstream sources. Run these commands from the repository root. The first two verify and unpack the hexagon traces. [Setup instructions](lean79/README.md#replay)

```sh
python -m lean79.Hexagons.prepare_proof_data projective
python -m lean79.Hexagons.prepare_proof_data corners
python lean79/build.py --lean-threads 1 --memory-mib 6144 ProofAudit
```

`ProofAudit` reports the axioms of 14 declarations when rebuilt. The build reuses compiled modules. The two compressed hexagon traces total about 155 MB and use about 500 MB after unpacking. [Axiom audit](lean79/ProofAudit.lean) · [Hexagon data](lean79/Hexagons/README.md)

[Results and references](CONTRIBUTIONS.md) · [79-point proof data](lean79/README.md) · [Moving-core data](lean79/MovingCore/README.md)
