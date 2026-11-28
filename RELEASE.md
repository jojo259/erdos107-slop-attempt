# Release verification

The files include Lean source, LaTeX manuscripts and PDFs, certificate data, and coordinate witnesses. `MANIFEST.sha256` lists the SHA-256 hash of each distributed file. The two compressed hexagon traces are the largest files and use about 500 MB after unpacking. [Replay instructions](README.md#replay)

## Verification record

The 28 November 2026 Lean audit checked 14 declarations. The axiom report listed `propext`, `Classical.choice`, `Quot.sound`, and auxiliary axioms from `native_decide`. Results using those auxiliary axioms rely on Lean’s compiler and native evaluator. [Axiom audit](lean79/ProofAudit.lean)

| Declaration or group | Native evaluations |
| --- | ---: |
| 79-point bound | 22, including 19 from Schroeder’s proofs |
| Alternating triangles | 9 for the upper bound, 4 for the example |
| Hexagon on 17 points | 3 |
| Corner deletion and balanced cut | 6 each, using the same hexagon checks |
| Mixed hexagon insertion and mutually avoiding halves | 1 each, using the same classification |
| Moving-core exclusions | 2 per exclusion |
| Moving-core coordinate witnesses | 4 for the 32-point witness, 3 for the 29-point witness |
| Two viewpoints and Left to Solve normalization | 0 |

The alternating-triangle witnesses, both hexagon premise sets, and both moving-core certificates were reproduced byte for byte. The unpacked hexagon traces matched their recorded SHA-256 hashes and byte counts. The two moving-core coordinate witnesses passed a separate exhaustive check of their seven-point subsets. [Hexagon data](lean79/Hexagons/README.md) · [Moving-core data](lean79/MovingCore/README.md)

All ten LaTeX manuscripts compiled with Tectonic. The PDFs are beside their sources and share one layout. To rebuild a PDF from the `papers` directory, run a command such as `tectonic es7-79.tex`. [Shared LaTeX style](papers/erdos107-paper.sty)
