# Results and references

Erdős Problem 107 asks whether $ES(n)=2^{n-2}+1$ for every $n\ge3$. The results here include an upper bound for $ES(7)$, restrictions on candidate configurations, and exact coordinate examples. [Problem statement](https://lefttosolve.com/p/Erdos107.erdos_107)

## Statements and dependencies

- **$ES(7)\le79$.** The proof combines a greedy selection and a finite exchange refutation with Schroeder’s 25- and 49-point bounds. [Lean](lean79/ES7Bound79.lean) · [LaTeX](papers/es7-79.tex) · [Schroeder](https://michaelschroeder.ai/research/ErdosSzekeres/companion)
- **Alternating triangles.** Nine vertex-disjoint, pairwise alternating triangles with vertices in general position force a convex heptagon. An exact configuration of eight avoids one. [Lean upper bound](lean79/AlternatingTriangles.lean) · [Lean example](lean79/Alternating/Example.lean) · [LaTeX](papers/alternating-triangles.tex)
- **Seventeen-point hexagon theorem.** The repository checks a projective proof of the known Szekeres–Peters theorem. [Lean](lean79/ES6Seventeen.lean) · [LaTeX](papers/seventeen-hexagon.tex) · [Szekeres–Peters](https://doi.org/10.1017/S144618110000300X) · [Prior Isabelle/HOL formalization](https://doi.org/10.1007/s10817-017-9423-7) · [Prior Lean work](https://doi.org/10.4230/LIPIcs.ITP.2024.35)
- **Hull-corner deletion and the 33-point cut.** From any three consecutive hull corners among 17 points in general position, one can be removed while retaining a convex hexagon. Every 33-point configuration in general position either contains a convex heptagon or admits a strict $16/17$ cut with a convex hexagon on each side. [Corner deletion in Lean](lean79/ES6CornerDeletion.lean) · [Corner deletion in LaTeX](papers/consecutive-hull-corners.tex) · [Balanced cut in Lean](lean79/ES7BalancedCut.lean) · [Balanced cut in LaTeX](papers/balanced-cut.tex)
- **Two viewpoints and mutually avoiding halves.** A line through the first viewpoint separates the second from the point set. Under general position and the stated polygon exclusions, $\binom{n-1}{2}+1$ points suffice for a triangle visible from both viewpoints. Adding a point to two mutually avoiding 16-point halves forces a convex heptagon if the resulting set is in general position. The proofs use Baek’s cup-cap boundary. [Two viewpoints in Lean](lean79/TwoViewpoints.lean) · [Two viewpoints in LaTeX](papers/two-viewpoints.tex) · [Mutually avoiding halves in Lean](lean79/MutuallyAvoidingHalves.lean) · [Mutually avoiding halves in LaTeX](papers/mutually-avoiding-halves.tex) · [Baek](https://arxiv.org/abs/2206.04260)
- **Moving cores.** Two labelled 29-point order types force a convex heptagon after any four additions in general position. One has a heptagon-free extension by three. [Lean and certificate data](lean79/MovingCore/README.md) · [LaTeX](papers/moving-cores.tex)

## Relation to Left to Solve

The included normalization theorem proves the geometric hypothesis `H1` of the linked seventeen-point reduction. It uses only the standard foundational axioms. The reduction also contains a finite statement for arbitrary anchored Boolean sign tables. [Problem page](https://lefttosolve.com/p/Erdos107.erdos_107) · [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/9100/files) · [Lean](lean79/LeftToSolveNormalization.lean) · [LaTeX](papers/left-to-solve-normalization.tex)

## Related work

- Hu, Shao, and Shen give the asymptotic bound $2^{n+O(n^{1/3})}$. [Asymptotic bound](https://arxiv.org/abs/2611.29344)
- Baek and Balko establish the conjectured threshold for recursively decomposable configurations. [Decomposable configurations](https://doi.org/10.1016/j.jcta.2026.106195)
- Dumitru uses four-point convexity in SAT refutations for anchored subfamilies at 33 points. [SAT formulation](https://arxiv.org/abs/2512.24061)
- Damásdi, Dong, Scheucher, and Zeng give 28-point configurations in which every single addition in general position produces a convex heptagon. [Saturation](https://doi.org/10.1016/j.ejc.2025.104236)
