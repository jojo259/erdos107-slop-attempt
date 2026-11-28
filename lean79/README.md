# The 79-point convex heptagon bound

`ES79.es7_le_79` states that every finite set of at least 79 planar points in general position contains a convex heptagon. The proof uses Schroeder’s 25- and 49-point bounds. [Lean declaration](ES7Bound79.lean) · [LaTeX manuscript](../papers/es7-79.tex) · [Schroeder’s release](https://michaelschroeder.ai/research/ErdosSzekeres/companion)

The Lean and LaTeX proofs use a path encoding with 1,614 input clauses and 760 reverse-unit-propagation additions.

## Replay

Replay requires Python 3.10 or later and Git. The build expects the following under `.es7-lean-deps`.

- Lean `v4.32.0-rc1`, commit `b4812ae53eea93439ad5dce5a5c26591c31cb697`. The default executable is `lean-4.32.0-rc1-windows/bin/lean.exe`. Use `--lean` for another installation of the same version.
- Mathlib in `mathlib`, checked out at `360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56`.
- The `es7_es8_bounds_81_319_v1/formal/sources` tree from Schroeder’s version-1 proof ZIP. Preserve the paths in the archive. The ZIP SHA-256 is `706786a26ec7537396c069fcedf89ab298618e0064a4be5944e96982e85a5fc2`. [Upstream download and checksums](https://michaelschroeder.ai/research/ErdosSzekeres/companion)

From the Mathlib checkout, fetch the cache with Lake from the pinned Lean toolchain. With the Windows toolchain installed as above, run

```powershell
..\lean-4.32.0-rc1-windows\bin\lake.exe exe cache get Mathlib
```

For other installations, run `lake exe cache get Mathlib` with `lake` from the same pinned toolchain. From the repository root, run

```sh
python lean79/build.py --lean-threads 1 --memory-mib 6144 ES7Bound79
```

The build caches compiled modules in `.es7-lean-deps/olean`. The `Certificate` and `PathEncoding` targets check the finite step separately. The full theorem uses three local native evaluations and 19 from the upstream bounds. [Verification record](../RELEASE.md#verification-record)
