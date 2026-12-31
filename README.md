# Two determinant transversals for progression-free sets modulo four

[Zenodo archive](https://doi.org/10.5281/zenodo.25834540)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

Another proof of the known [Croot–Lev–Pach Theorem 1, p. 332](https://annals.math.princeton.edu/wp-content/uploads/annals-v185-n1-p07-p.pdf#page=2). For every n ≥ 1 and every subset of (ℤ/4ℤ)ⁿ with no pairwise distinct a,b,c satisfying a+b=2c, the exact original entropy bound holds. Two determinant transversals assign distinct parity pivots and pair fibre pivots, without regularization or Cartesian powers. The ordered version and finite coefficient estimate are additional paper results. No claim of optimality or priority.

已知定理的另一证明：[Croot–Lev–Pach 定理 1，第 332 页](https://annals.math.princeton.edu/wp-content/uploads/annals-v185-n1-p07-p.pdf#page=2)。对每个 n≥1，凡 (ℤ/4ℤ)ⁿ 中无两两互异 a,b,c 满足 a+b=2c 的子集，均得原文精确熵上界。先给各奇偶类分配互异主元，再配对类内主元，不需等大化或取笛卡尔幂。不同列序推广和有限系数界为纸面附加结论。不声称最优或首次证明。

## Verification

Lean 4.36.0 with Mathlib, eleven standard-axiom reports. Budget.clp_theorem_1 proves the original bound and attainment of its entropy maximum, including n=0. Ordered tails for independent orders, the finite coefficient corollary and its asymptotic estimate are on paper. Python checks every subset through n=2.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Croot–Lev–Pach, Annals of Mathematics 185 (2017), 331–337, Theorem 1](https://doi.org/10.4007/annals.2017.185.1.7)
- [Definition and Theorem 1, pp. 331–332](https://annals.math.princeton.edu/wp-content/uploads/annals-v185-n1-p07-p.pdf#page=2)
- [Petrov–Pohoata, Israel Journal of Mathematics 236 (2020), 345–363, group ring proof](https://doi.org/10.1007/s11856-020-1977-0)
- [Petrov–Pohoata, preprint Section 4, Theorem 4.1](https://arxiv.org/pdf/1805.05549#page=6)
- [CslibFrontier, CrootLevPach module](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Combinatorics/Additive/EllenbergGijswijtCapSetAndNaslundSawin/CrootLevPach.html)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
