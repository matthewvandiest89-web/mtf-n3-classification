# problem4/ — computations for Problem 4 of Li–Li (Section 9 of the paper)

This folder contains the computer checks behind Section 9 of the paper (`../paper/main.pdf`): Problem 4 of
Li–Li under the readings (E-max) and (E) of blow-ups with empty classes. The reading (L) (Corollary D) is
covered by `../computations/problem4_lp.py`. The mathematics, the definitions and the proofs are in the paper.
Section 9.8 (Table 3) of the paper says which statements are proved by hand, which are formalized in Lean, and
which are computed. Statement numbers below are those of the paper.

All decisions are exact (integer or rational arithmetic, or exhaustive search). Floating-point LP is used only
to propose vectors, and these are then re-checked exactly. No nauty/geng and no external graph catalogue are used.

## Running

Run every script from inside this folder (`cd problem4`). Some scripts read
`../computations/out/census_normalform.json` (the 50 normal-form graphs of the census, Appendix C), and
`check_sporadic.py` and `final_verify.py` import `../computations/families.py` (which needs `numpy`). The other
dependencies are `numpy` and `scipy` (for `towers_gen.py`, `towers_random.py` and `noslack_exact.py`) and
Python ≥ 3.9; see `../computations/README.md` for the pip line. The `.out` files were produced by

    { time python3 SCRIPT.py ARGS; } > SCRIPT.out 2>&1

so most of them end with the `real/user/sys` lines of `time`. Apart from timings, a rerun reproduces every
`.out` file exactly (the random tests use fixed seeds). This was checked for all files, except the long runs
`brute_L3`/`brute_L4`, for which the first 10 minutes of output were compared, and the stopped runs
`brute_L5`/`L6`/`X16`. The runtimes below are approximate
(single-threaded).

## Library modules (no output)

| file | content |
|---|---|
| `common.py` | graph6, bitset induced-subgraph search, colourings, twin quotient, blow-ups, Vega graphs Υ_i^{μν} from the definition |
| `vemb.py` | the embedding criterion, Proposition 9.6 (type maps, Definition 9.5, and the acyclic digraph D), with explicit realisation of every positive answer |
| `rlib.py` | a second, independent library (shares no code with `common.py`/`vemb.py`): graph utilities, Vega graphs, brute-force induced-subgraph search, its own implementation of Proposition 9.6 |
| `canon2.py` | canonical form by individualisation–refinement (used for isomorphism rejection) |

## Scripts

| script | command | runtime | output | supports |
|---|---|---|---|---|
| `enum_mtf.py` | `python3 enum_mtf.py 15` | 3 s | `enum_mtf.out` | Theorem E(2), minimality of 15 and uniqueness of H15, argument (i) of the proof. It enumerates all MTF graphs with δ ≥ n/3 and a vertex of degree > n/3 for n ≤ 15, without Theorem A or the census, and tests their twin quotients with Proposition 9.6 (`rlib.py`). Result: no counterexample for n ≤ 14, and exactly one for n = 15, isomorphic to H15 = `N]CaC?rr?mDWROb_?Fw`. |
| `slack_census.py` | `python3 slack_census.py` | 3 s | `slack_census.out` | Theorem E(2), argument (ii) (uses Theorem A and the census). It gives the least order of a blow-up with slack for every strict tower of the census that does not embed. |
| `verify_ab.py` | `python3 verify_ab.py` | 1 s | `verify_ab.out` | Proof of Theorem E(2), χ = 4: no blow-up of L2 with n ≤ 20 has slack; G21 = L2[m] (n = 21, degrees 7²⁰8¹, MTF, χ = 4, twin quotient L2). It also checks Section 9.2: T(P3) ≅ Υ_2 − {3, v, w, y}, F_1(0120) ≅ Υ_3 − {0, 5, y}, G15 ≅ Υ_3^{00}[m], Υ_1 induced in Υ_2, and that our Vega graphs equal those of Li–Li's verbal definition (i ≤ 8). |
| `verify_l4.py` | `python3 verify_l4.py` | 35 s | `verify_l4.out` | Proof of Theorem E(2), χ = 4: blow-ups of L4 with slack need n ≥ 27. |
| `enum_tf_small.py` | `python3 enum_tf_small.py 10` | 4 min | `enum_tf_small.out` | Theorem E(3), minimality, without Theorem A. It enumerates all triangle-free graphs on ≤ 10 vertices (counts 1, 2, 3, 7, 14, 38, 107, 410, 1897, 12172) and tests every graph with δ ≥ n/3 and a vertex of degree > n/3. Result: no counterexample for n ≤ 7, only Q3 for n = 8, and two each for n = 9, 10. |
| `partB_search.py` | `python3 partB_search.py 11` | 50 s | `partB_search.out` | Theorem E(3), the second search, which uses Theorem A and the census. It covers the non-maximal graphs as spanning subgraphs of MTF graphs, for n ≤ 11, and agrees with `enum_tf_small.out` for n ≤ 10. |
| `final_verify.py` | `python3 final_verify.py` | 1.5 min | `final_verify.out` | (1) Proposition 9.13: the explicit embeddings of F_r(0120) and F_r(01201), checked for r ≤ 12. (2) H15 (Section 9.4): the graph6 string, MTF, twin-free, degrees 5¹⁴6¹, 3-colourable, no embedding, contains K. (3) Theorem E(3): Q3 and the crown graphs S_t do not embed, and the orders of the blow-ups of Q3 with slack. |
| `iter_towers.py` | `python3 iter_towers.py 3` | < 1 s | `iter_towers.out` | Proposition 9.14 for j ≤ 3: H_1 ≅ H15, and for each H_j, MTF, twin-free, no embedding, and the exact weighting with slack; blow-ups of orders 24, 48, 96. |
| `check_K.py` | `python3 check_K.py` | 30 s | `check_K.out` | Corollary 9.10 for K = Cay(Z_12, {±2, ±3}), proved there by hand. Computer cross-check: K ≅ the census tower `K@HIbAJdTKZ?`; K does not embed, by Proposition 9.6 and by brute force in Υ_i^{00} for i ≤ 13 (complete by Corollary 9.8). |
| `check_sporadic.py` | `python3 check_sporadic.py` | 16 s | `check_sporadic.out` | (1) A cross-check of `vemb.py` (Proposition 9.6) against brute force: 60 random induced subgraphs of Vega graphs, and the 15 normal-form census graphs with ≤ 13 vertices. (2) L1–L6, X16 and Y14 do not embed (Proposition 9.11 for L2 and L4). (3) F_r(0120) and F_r(01201) embed, r ≤ 8 (cf. Proposition 9.13). |
| `test_criterion.py` | `python3 test_criterion.py` | 2 min | `test_criterion.out` | The second implementation (`rlib.py`) of Proposition 9.6 against brute force: 300 random induced subgraphs of Υ_i (i ≤ 6), all accepted and realised, and 400 random triangle-free graphs on 5–10 vertices, all in agreement. It also checks Lemma 9.7 for 3 ≤ i ≤ 15. |
| `verify_c.py` | `python3 verify_c.py 16` | 4 min | `verify_c.out` | Lemma 9.7 (labelled check, 2 ≤ i ≤ 30) and a sanity test of the search. Also the brute-force cross-check of Proposition 9.11 for L2: no copy in Υ_j^{00}, 2 ≤ j ≤ 16. |
| `brute_checks.py` | `python3 brute_checks.py NAME` | see below | `brute_NAME.out` | Brute-force induced-subgraph search in Υ_i^{00}, up to the bound of Corollary 9.8 (independent of Proposition 9.6). Q3 (i ≤ 9, < 1 s) and L1 (i ≤ 12, 10 s) are complete. L3 (i ≤ 14, 25 min) and L4 (i ≤ 15, 45 min) are complete; this is the L4 cross-check of Proposition 9.11. T14 = `` M??GhTI`Zo\|OlGtO? `` (i ≤ 15, 40 s) and T15 = H15 (i ≤ 16, 4–6 min) are complete. L5, L6 and X16 were stopped after i = 11 (about 6 min; `Terminated` in the file). This is not needed, because these graphs admit no slack and so never occur in Theorem E(1). |
| `towers_census.py` | `python3 towers_census.py` | 2 s | `towers_census.out` | Theorem 9.12 on the 25 strict towers of the census. The conditions (a) embeds, (b) no induced Q3, (c) no induced K, (d) ordered / no rotating hexagon and (e) induced in Υ_j^{00} − {x, y} agree: 9 towers embed and 16 do not. |
| `towers_gen.py` | `python3 towers_gen.py 8` | 10 s | `towers_gen.out` | Theorem 9.12 (a)–(e) on all strict towers with ≤ 8 lights, generated independently of the census (counts 1, 1, 1, 2, 1, 3 for n = 9, …, 14). |
| `towers_random.py` | `python3 towers_random.py 14 1` | 30 s | `towers_random.out` | Theorem 9.12 (a)–(e) on 400 random strict towers with 9–14 lights. |
| `verify_f2.py` | `python3 verify_f2.py` | < 1 s | `verify_f2.out` | Explicit embeddings of F_1(01201), F_2(0120) and F_2(01201) in Υ_i^{00} with the least i (cf. Proposition 9.13). |
| `noslack_exact.py` | `python3 noslack_exact.py` | 2 s | `noslack_exact.out` | Section 9.1, the remark on strict towers, and Section 9.9. For every vertex v of each of the 36 boundary graphs of the census, it gives an exact certificate: either an integer point of P_H with slack at v, or an integer c ≥ 0 with c_v > 0 and 3Ac ≤ (Σc)1. Exactly 8 graphs admit no slack: the towers `K@HIbAJdTKZ?`, `MK???@YVDEskNoro?` and `OIQ\T_WAOcCfPM?psFM@q`, and L1, L3, L5, L6, X16. This is the "no slack" fact used in the proofs of Corollary D and Theorem E(1). |

The commands above are the ones that produced the committed outputs. The defaults of the optional arguments
are the same values.
