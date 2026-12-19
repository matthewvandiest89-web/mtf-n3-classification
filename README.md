# Maximal triangle-free graphs with minimum degree at least n/3

**Author:** Matthew Leroy van Diest ([ORCID 0009-0004-7741-2537](https://orcid.org/0009-0004-7741-2537))  
**DOI:** [10.5281/zenodo.25429636](https://doi.org/10.5281/zenodo.25429636) (archived copy on Zenodo)

This repository contains a complete classification of the maximal triangle-free graphs on `n` vertices
with minimum degree at least `n/3`, and in particular of those with minimum degree **exactly** `n/3`.
This answers Problem 3 of J. Li and X. Li (arXiv:2609.24097):

> **Problem 3.** Characterize all the n-vertex maximal triangle-free graphs with minimum degree exactly n/3.

The whole proof, including every finite computation, is formalized and checked in Lean 4 / Mathlib.

## Main result (Theorem A)

Let `G` be a graph on `n ≥ 2` vertices. Then `G` is maximal triangle-free with `δ(G) ≥ n/3` if and only
if `G` is a blow-up `H[m]` (every vertex `v` of `H` replaced by an independent set of size `m(v) ≥ 1`),
where `3·Σ_{u∈N(v)} m(u) ≥ Σ_u m(u)` for every vertex `v`, and `H` is exactly one of:

* (A) an Andrásfai graph `Γ_k`, `k ≥ 1`;
* (V) a Vega graph `Υ_i^{μν}`;
* (T) a strict tower;
* (S) one of six sporadic graphs `L1`–`L6` (12 to 16 vertices);
* (F) a member of one of two infinite families `F_r(0120)`, `F_r(01201)`, `r ≥ 1`;
* (X) one exceptional graph `X16` on 16 vertices.

Moreover `H` is the twin quotient of `G` (unique up to isomorphism) and the six classes are disjoint. In
the cases (T), (S), (F), (X) every such `G` has `δ(G) = n/3` exactly; in the cases (A), (V), `δ(G) = n/3`
if and only if the weight condition holds with equality for some vertex. The chromatic number is 2, 3 or
4 according to the class. See the paper for the precise statement.

The step for graphs that are not 3-colourable (the "Vega" case) follows the argument of Łuczak, Polcyn and
Reiher (J. Graph Theory 2026, arXiv:2406.10745) step by step; it is written out in full in Appendix A of
the paper and formalized here, so the proof uses no theorem from the literature as a black box.

## Problem 4 of Li–Li (Question 5.4 of Łuczak–Polcyn–Reiher)

> **Problem 4.** Let G be an n-vertex triangle-free graph with δ(G) ≥ n/3. If G contains a vertex of degree
> greater than n/3, must G be a blow-up of a Vega graph?

The paper answers this negatively under each of three readings of "blow-up" (Section 9):

* **(L) Classes non-empty** (the reading of Łuczak–Polcyn–Reiher), Corollary D. Here the negative answer was
  already known: a 3-chromatic 9-vertex example appears in a note of Hazan (July 2026), and a Lean refutation
  of Question 5.4 with it was made public in December 2026. New are the 4-chromatic counterexamples (smallest
  `G15`, 15 vertices) and the description of *all* counterexamples: a maximal triangle-free G with δ ≥ n/3 and a
  vertex of degree > n/3 is a counterexample iff its twin quotient is a strict tower, `L2`, `L4`, `F_r(0120)` or
  `F_r(01201)`.
* **(E-max) Empty classes allowed, G maximal triangle-free**, Theorem E (1)–(2): G is a counterexample iff its
  twin quotient is `L2`, `L4`, or a strict tower containing an induced cube `Q_3`. The least order is 15, attained
  only by `H15`; the least 4-chromatic one has 21 vertices (`G21`, a blow-up of `L2`).
* **(E) Empty classes allowed, G arbitrary**, Theorem E (3): the cube `Q_3` (8 vertices) is the smallest
  counterexample and the only one on 8 vertices.

What is machine-checked in Lean: the counterexamples `G15`, `G21`, `H15`, `Q_3`, the non-embedding of `Q_3`, `K`
and `H15` in Vega graphs (via the cube lemma of Łuczak–Polcyn–Reiher) and of `L2`, and the description of all
counterexamples under (L) (except that excluding the graphs without slack is computed). The case `L4`, the minimality and uniqueness statements are proved by hand from
Theorem A together with finite computations in `problem4/`; the minimality statements for order 15 and for
`Q_3` come from exhaustive enumerations that do not use Theorem A. Section 9.8 of the paper lists the status of
every statement.

## Contents

| Folder | What it is |
|---|---|
| `paper/` | The paper (`main.tex`, `references.bib`, compiled `main.pdf`). |
| `lean/` | Lean 4 + Mathlib formalization. Final theorem: `ZoomN3.theoremA_complete` in `ZoomN3/TheoremAComplete.lean`. [`lean/README.md`](lean/README.md) maps the statements of the paper to their Lean names; `axioms.log` lists the axioms of every result. |
| `computations/` | Python scripts and logs of the finite computations C1–C6, X16 and the census (see [`computations/README.md`](computations/README.md)). They were used to find and cross-check the results; the computations the proof needs are redone inside Lean. |
| `problem4/` | Python checks for Problem 4: the embedding criterion for Vega graphs, the towers, the graphs without slack, and the exhaustive enumerations behind the minimality statements of Theorem E (see [`problem4/README.md`](problem4/README.md)). Run from inside the folder. |

## Running the Python checks

Python ≥ 3.9 with `pip install numpy scipy sympy networkx python-sat`. Each folder's README lists every script
with the statement of the paper it supports, the command, the running time and the output file it reproduces.

## Checking the Lean proof

Requirements: [elan](https://github.com/leanprover/elan). The toolchain (`lean-toolchain`, Lean
`v4.37.0-rc2`) and the Mathlib revision (`lake-manifest.json`, commit `0c200c9b`) are pinned.

```sh
cd lean
lake exe cache get      # download prebuilt Mathlib
lake build              # about 22 minutes on 4 cores; up to ~7 GB memory for the largest files
lake env lean ZoomN3/Axioms.lean   # prints the axioms of every main result
```

Expected: the build completes without errors and without `declaration uses 'sorry'`; every result,
including `theoremA_complete`, depends only on `propext`, `Classical.choice` and `Quot.sound`. The project
uses no `sorry`, no additional `axiom` and no `native_decide`; finite certificates are checked by the Lean
kernel (`decide +kernel`).

## Use of AI tools

The research, the proofs, the Lean formalization and the paper were produced with substantial
assistance of AI language models. Correctness does not rest on that: the complete proof is checked by
the Lean kernel, and the written proofs were additionally checked in independent referee passes. See the
section "Use of AI tools" in the paper.

## Licence

* Paper (`paper/`): [CC BY 4.0](paper/LICENSE-CC-BY-4.0.txt).
* Code (Lean, Python): [Apache License 2.0](LICENSE).

## Citation

See `CITATION.cff`, or:

```bibtex
@misc{vanDiest2026mtf,
  author = {van Diest, Matthew Leroy},
  title  = {Maximal triangle-free graphs with minimum degree at least $n/3$},
  year   = {2026},
  note   = {Paper and Lean 4 formalization},
  doi    = {10.5281/zenodo.25429636},
  url    = {https://github.com/matthewvandiest89-web/mtf-n3-classification}
}
```
