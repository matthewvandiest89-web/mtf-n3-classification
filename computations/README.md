# computations/ — finite computations for Theorem A and Corollary D

This folder holds the Python scripts for the finite computations C1–C6 of the paper (`../paper/main.pdf`,
Section 10.1 and Appendix C), the census test of Appendix C, and the checks for Corollary D (reading (L) of
Problem 4, Section 9.1). The mathematics is in the paper. C1–C6 are also checked by the Lean kernel
(`../lean`), so these scripts are an independent cross-check, not part of the formal proof.
`../problem4/README.md` covers the readings (E-max) and (E) of Problem 4.

All decisions are made in exact arithmetic. Floating-point LP (scipy) is used only to propose certificates, and
these are then re-checked exactly. Chromatic numbers are computed with a SAT solver (python-sat). No nauty/geng
is used.

## Requirements

Python ≥ 3.9 and

    pip install numpy scipy sympy networkx python-sat

(tested with Python 3.13, numpy 2.5, scipy 1.18, sympy 1.14, networkx 3.7, python-sat 1.9).
`scipy.optimize.milp` (in `problem4_lp.py`) needs scipy ≥ 1.9. Run every script from inside this folder
(`cd computations`). Each script writes its log to standard output.

## Library modules (no output)

| file | content |
|---|---|
| `lib.py` | graph6, MTF and twin tests, twin quotient, blow-ups, hexagon frames, exact weight decisions (`classify_weights`: above / boundary / no positive point / below, with integer certificates), chromatic number (python-sat), isomorphism (networkx VF2) |
| `families.py` | explicit constructions of every graph named in Theorem A: Andrásfai graphs Γ_k, Vega graphs Υ_i^{μν}, towers T(L, p), fat word graphs, the families F_r(word), the graph6 strings of L1–L6 and X16 |

## Scripts

| script | command | runtime | output | supports |
|---|---|---|---|---|
| `hexchecks.py` | `python3 hexchecks.py 8 > out/hexchecks.log` | 1.5 min | `out/hexchecks.log` | Section 5. C2: the 69 fat word graphs of Proposition 5.14 (b), 20 of them in normal form. C3: the word graph of Proposition 5.12 is L6. C4: F_r(0120) and F_r(01201) for r ≤ 8 (Section 8, Step 4). C6: P_H of L1–L6 and X16 (the table in Appendix C). |
| `order4.py` | `python3 order4.py > out/order4.log` | 6–8 min | `out/order4.log` | Section 6. C1 (Fact 6.1, Table 5): the twelve 4-regular triangle-free graphs on 12 vertices (32,418 labelled outputs). C5: the verdicts for the 94 variants in the proof of Theorem 6.7, the 82 mode assignments, and the 256 graphs D(P) of the Chvátal graph R4. |
| `x16.py` | `python3 x16.py > out/x16.log` | 2 s | `out/x16.log` | C5, R4 part: which of the 256 graphs D(P) are X16 or L6 (with the port types used). It also checks that L2 and L3 have no admissible 15-vertex blow-up with one doubled vertex. |
| `final_checks.py` | `python3 final_checks.py > out/final_checks.log` | 2 s | `out/final_checks.log` | Proof of Corollary D, "Minimality, given Theorem A": L2, L3 and F_1(01201) have no admissible m with Σm = 15, and L4 with m ≡ 1 has δ = 4 < 5. Section 9.9 "Regular graphs": the exact rational null space of 3A − J. L1, L3, L5, L6 and X16 have regular blow-ups; L2, L4 and F_r (r ≤ 3) have none, with exact certificates. This is also the fact, used in the proof of Corollary D, that every solution of (3A − J)w = 0 for L2 or L4 vanishes somewhere. Finally, pairwise non-isomorphism of these graphs. |
| `problem4_lp.py` | `python3 problem4_lp.py > out/problem4_lp.log` | 5 s | `out/problem4_lp.log` | Corollary D (reading (L)). First, G15 = F_1(0120)[m]: graph6 `N?Kuf?MwMWCPCTCXX_W`, MTF, degrees 5¹⁴6¹, χ = 4, twin quotient F_1(0120). Second, for each of the 36 boundary graphs of the census, the least order of a blow-up with δ = n/3 and a vertex of degree > n/3: 9 for T(P3), 15 for F_1(0120), 21 for L2, 30 for F_1(01201). This uses an integer LP with 1 ≤ m_v ≤ 60; every minimiser is re-checked exactly. The "None" lines only say that this bounded search found no slack; the exact no-slack certificates are in `../problem4/noslack_exact.out`. |
| `census.py` | `python3 census.py LISTDIR 17 > out/census.log` | about 2 min (given the lists) | `out/census.log`, `out/census_normalform.json` | The census of Appendix C (a test, not used in any proof). It gives the exact verdict for all 25,380 twin-free MTF graphs with n ≤ 17, and recognises each of the 50 graphs in normal form as a graph of Theorem A. **The input lists `LISTDIR/twinfree_h{n}.g6` (all twin-free MTF graphs on n vertices, graph6) are not included in this repository**, so this script cannot be rerun from the repository alone. Its outputs are included. `out/census_normalform.json` (the 50 normal-form graphs with their verdicts, certificates and labels) is read by `problem4_lp.py` and by several scripts in `../problem4`. Running `census.py` overwrites that file. |
| `test_basic.py` | `python3 test_basic.py` | 1 s | none | A smoke test of `lib.py` and `families.py` (asserts plus a printed table). It is not used by the paper. |

Apart from timings, rerunning `hexchecks.py`, `order4.py`, `x16.py`, `final_checks.py` and `problem4_lp.py`
reproduces the committed logs exactly.
