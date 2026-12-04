# Point-Detaching Flat Deformations of Even-Degree Apolar Algebras (`ARXM-30168`, Problem XIX)

[![Verify Lean 4](https://github.com/sntntHb/even-degree-apolar-deformation-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/even-degree-apolar-deformation-lean4/actions/workflows/verify.yml)
[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4188](https://img.shields.io/badge/unsolved--science-PR%20%234188-purple.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4188)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24786353.svg)](https://doi.org/10.5281/zenodo.24786353)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24786351.svg)](https://doi.org/10.5281/zenodo.24786351)

This repository resolves **Problem XIX (`\label{prob:evenDegree}`, *Odd behaviour of even degrees*)** (lines 827–849) of Joachim Jelisiejew, *Open problems in deformations of Artinian algebras, Hilbert schemes and around* ([arXiv:2307.08777v2](https://arxiv.org/abs/2307.08777v2)):

> **Problem XIX (`\label{prob:evenDegree}`):** Fix an even $j > 2$. Let $F$ be a general form of degree $j$ in $n$ variables, and let $\Gamma = \mathrm{Spec}(S/I)$ where $I = \mathrm{Ann}(F)$ inside $\mathbb{A}^n$. Does $[\Gamma] \in \mathrm{Hilb}_d(\mathbb{A}^n)$ lie on a unique elementary component which is everywhere nonreduced for "most" pairs $(j, n)$?

---

## Main Theorem

For **every** even integer $j = 2k \ge 4$ and **every** dimension $n \ge 2$ over an algebraically closed field $k$ of characteristic $0$ or $> j$, every general degree $j$ form $F$ in $n$ variables possesses an explicit flat linear $1$-parameter deformation $\mathcal{Z} = \mathrm{Spec}(S[t]/I_t) \to \mathbb{A}^1_t$ inside $\mathrm{Hilb}_d(\mathbb{A}^n)$ satisfying:

1. **Central fiber:** $\mathcal{Z}_0 = \Gamma$, of degree

$$d = 2\sum_{m=0}^{k-1}\binom{n+m-1}{m} + \binom{n+k-1}{k}.$$

2. **Disjoint generic splitting ($t \neq 0$):**

$$\mathcal{Z}_t = \Gamma'_t \sqcup \{p_t\}, \qquad \Gamma'_t = \mathrm{Spec}\bigl(S/\mathrm{Ann}_S(\tilde{F}_t)\bigr), \qquad p_t = (-t c_k, 0, \dots, 0) \neq 0,$$

where $\Gamma'_t$ is local Gorenstein of degree $d - 1$ supported at the origin and $p_t$ is a smooth simple point distinct from $0$.
3. **Geometric refutation:** $[\Gamma]$ lies on a **non-elementary** irreducible component $\mathcal{C}$ strictly containing the closure $\mathcal{A}$ of apolar algebras; $\mathcal{A}$ is **never** an irreducible component; and every rank-1 degree $-1$ tangent vector extends linearly to all orders to detach a smooth point.

Under a secondary literal reading allowing a non-elementary component and some hypothetical larger non-apolar elementary component to meet at $[\Gamma]$, our construction rules out the apolar locus itself being an elementary component.

---

## Proof Summary

| Step | Lean Formalization | Key Mathematical Ingredient |
|---|---|---|
| **1. Rank-1 catalecticant drop** | `rank1_annihilates_u0`, `rank1_kernel_eq_span` | Invertible middle catalecticant $M$ with $c_k \neq 0$ and leading term $G = F - \frac{1}{c_k (2k)!} y_1^{2k}$ satisfies $\ker M(G) = k \cdot u_0$. |
| **2. Lower-degree annihilator triviality** | `domain_lower_ann_zero` | For degrees $0 \le m \le k-1$ and $n \ge 2$, multiples of $p$ landing in $k \cdot u_0$ force $p = 0$, giving $\dim(S \circ \tilde{F}_1) \ge \dim(S \circ G) = d - 1$. |
| **3. Exponential-tail cancellation** | `exp_tail_cancellation_low`, `exp_tail_cancellation_mid`, `exp_tail_cancellation_high` | Truncating $\tilde{F}_1 = F - c_k^{-(2k+1)} \sum_{r=0}^{2k} \frac{(-c_k)^r}{r!} y_1^r$ gives $(g_0 + u_0) \circ \tilde{F}_1 = 0$ and $(g_0 + u_0)(p_1) = 0$ (`point_vanishing_identity`). |
| **4. Comaximality & graded flatness** | `bezout_comaximal`, `graded_flatness_from_fiber_bound`, `torsion_free_of_deg1_injective`, `even_degree_splitting_summary` | Explicit Bézout comaximality between $x_1^{2k+1}$ and $x_1 + c_k$ forces $\dim(S/I_1) \ge d$, proving freeness $S[t]/I_t \simeq k[t]^{\oplus d}$. |

---

## Repository Contents

* [EvenDegreeDeformation.lean](EvenDegreeDeformation.lean) — Pure Lean 4 (`v4.36.0`) formalization (959 lines, zero external imports, all 12 checked theorems depend strictly on `[propext, Classical.choice, Quot.sound]` or `[]`).
* [verify_all.py](verify_all.py) — Independent pure-stdlib Python exact rational verifier for $(n, j) \in \{(2,4), (3,4), (4,4), (5,4), (2,6), (3,6), (4,6)\}$ (exit code `0`).
* [paper/even_degree_deformation.tex](paper/even_degree_deformation.tex) — Standalone LaTeX manuscript with complete proofs and 2023–2026 prior-art audit.
* `lean-toolchain`, `CITATION.cff`, `.zenodo.json`, `LICENSE` — Reproducibility and archival metadata.

## Reproducibility

```bash
lean EvenDegreeDeformation.lean
python verify_all.py
```
