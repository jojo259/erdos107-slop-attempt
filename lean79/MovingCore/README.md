# Moving-core certificates

The four-addition exclusions fix the old triple signs and allow the real coordinates to vary. The five-layer core has a heptagon-free 32-point extension. The other core has a checked heptagon-free 29-point realization. [Five-layer theorem](FiveLayers.lean) · [One-heptagon deletion](Unique.lean) · [LaTeX](../../papers/moving-cores.tex)

| Core | Original clauses | Retained clauses | Retained variables | RUP additions |
| --- | ---: | ---: | ---: | ---: |
| Five-layer deletion | 583,527 | 76,214 | 20,111 | 12,487 |
| One-heptagon deletion | 626,949 | 72,670 | 18,990 | 7,516 |

Each original formula has 24,138 variables. The exporter replays the original derivation, retains the input clauses referenced by propagation hints, and renumbers the variables and clause identifiers. [Five-layer trace](../../heptagon_extensions/core_exchanges/tree_five_hex_core_drop_29.json.gz) · [One-heptagon trace](../../heptagon_extensions/core_exchanges/tree_unique4_00_16_17_32.json.gz) · [32-point coordinates](../../triangular_groups/sharp_32.xy)

Lean checks the geometric reasons for the input clauses and replays the traces with its verified LRAT checker. An exact integer search checks the coordinate witnesses.

## Regeneration and replay

Run from the repository root. The final command checks the included data.

```sh
python -B -m lean79.MovingCore.export five_layers
python -B -m lean79.MovingCore.export unique
python lean79/build.py --lean-threads 1 --memory-mib 6144 MovingCore.FiveLayers MovingCore.Unique
```

Each exclusion uses two native evaluations. The 32-point and 29-point witnesses use four and three respectively.
