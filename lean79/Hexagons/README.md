# Hexagon certificates

The seventeen-point theorem uses the first refutation. The consecutive-corner deletion theorem uses both. [Seventeen-point proof](../../papers/seventeen-hexagon.tex) · [Corner-deletion proof](../../papers/consecutive-hull-corners.tex)

| Sixteen-point chart | Variables | Input clauses | RUP additions | Packed bytes |
| --- | ---: | ---: | ---: | ---: |
| At infinity, with no five-cap | 2,304 | 24,494 | 717,307 | 76,458,220 |
| Both extreme labels required in every five-cap | 2,746 | 26,029 | 695,103 | 78,154,956 |

The replay verifies the unpacked traces against their recorded SHA-256 hashes. Lean checks the geometric interpretation of the input clauses and replays the refutations with its verified LRAT checker. [Replay commands](../../README.md#replay)

To regenerate the initial clauses, variable maps, and premise records, run

```sh
python -m lean79.Hexagons.prepare_projective_certificate --case projective
python -m lean79.Hexagons.prepare_projective_certificate --case corners
```

CaDiCaL 1.9.5 generated the traces, and DRAT-trim checked them independently. The trimmed traces were renumbered to match Lean’s indexed formula. All additions use reverse unit propagation.
