# Lean formalization

A Lean 4 + Mathlib formalization of the paper *Maximal triangle-free graphs with minimum degree at
least n/3* (`../paper/main.tex`). Everything lives in namespace `ZoomN3`. The final theorem is

```lean
theorem ZoomN3.theoremA_complete : ZoomN3.TheoremA_complete     -- ZoomN3/TheoremAComplete.lean
```

This is the whole of Theorem A of the paper: (i) ⇔ (ii) and parts (a)–(d), including uniqueness of
`H` and parts (b), (c) for `G` itself. No theorem from the literature is assumed. The step "D_4 ⇒
Vega" of Łuczak–Polcyn–Reiher (Corollary T) is proved as well (Section 7 and Appendix A of the
paper). Section 10 of the paper, "What is formalized", describes the statement and says what is
*not* formalized.

## Building and checking

You need [elan](https://github.com/leanprover/elan). The toolchain (`lean-toolchain`: Lean
`v4.37.0-rc2`) and Mathlib (`lake-manifest.json`: commit `0c200c9b`) are pinned.

```sh
cd lean
lake exe cache get                  # download prebuilt Mathlib
lake build                          # about 22 minutes on 4 cores; up to ~7 GB memory for the largest files
lake env lean ZoomN3/Axioms.lean    # prints the axioms of every main result (compare axioms.log)
```

`ZoomN3/Axioms.lean` is not part of `lake build`. It runs `#print axioms` on 330 results, and
`axioms.log` is its output.

`lakefile.toml` sets `allowNonModules = true`. Mathlib declares `requiresModuleSystem`, and
without this option Lake warns for every file here that imports Mathlib without a `module` header.

## Conventions

* No `sorry`, no `axiom` declarations, no `native_decide`, `implemented_by` or `unsafe` anywhere
  in the project.
* Every result depends only on `propext`, `Classical.choice` and `Quot.sound`, the standard axioms
  of Lean and Mathlib (see `axioms.log`; there is no `sorryAx`).
* Finite certificates are Boolean checkers with soundness proofs (`Cert.lean`, `C1Search.lean`,
  `C2Check.lean`, `C5Check.lean`, `P4Search.lean`). Each is evaluated by the kernel with
  `decide +kernel`. Proofs for all parameters (`k`, `i`, `r`) use ordinary tactics (`omega`,
  `simp`, …).
* The certificate data were produced by untrusted Python scripts (`scripts/`, see
  `scripts/README.md`). Lean re-checks all of it.
* Formalization choices: "`G = H[m]`" is `Nonempty (G ≃g blowup H m)`. Here `blowup H m` is
  `H.comap Sigma.fst` on `Σ w, Fin (m w)`, which allows `m w = 0`; Theorem A asks for `m ≥ 1`.
  Degrees are `wdeg G 1`, or Mathlib's `degree`/`minDegree`. Weightings are rational, and strict
  towers use a rational admissible weighting.

**Numbering.** Many Lean names and source comments use the numbering of an earlier draft of the
paper, for example `fact_8_1` (paper Fact 6.1), `Theorem79.lean` (Theorem 5.15), `Theorem87.lean`
(Theorem 6.7), `lemma_3_5` (Lemma 2.7) and `HexFr.lemma_7_1` (Lemma 5.7). The table below gives
the paper's numbering. As a rule, draft Lemma 3.1–3.5 is paper 2.1, 2.4, 2.5, 2.6, 2.7. Draft
§4 and Lemmas 5.1–5.5 keep their numbers. Draft 6.1 is paper 5.6, draft 7.x is paper 5.(x+6), and
draft 8.x is paper 6.x. Draft §9 is paper §8, draft §10 is Appendix C, and draft Proposition 11.1
is paper Proposition 9.1. The appendix lemmas keep the names of [LPR] (G5–G14, V15–V25,
W26–W28, A29–A43; Lean `A30` is [LPR 4.30], paper Claim A.31).

## Concordance: paper → Lean

All names are in namespace `ZoomN3`. Files are in `ZoomN3/`.

### Theorem A (Sections 1 and 8)

| paper | Lean name | file |
|---|---|---|
| Theorem A, complete | `theoremA_complete : TheoremA_complete` | `TheoremAComplete.lean` |
| (i) ⇔ (ii), (a) (twin-free, classes disjoint), (b), (c) for `H`, (d) | `theoremA_full : TheoremA_all` | `VegaFinal.lean` |
| (a): `H` is the twin quotient, unique up to isomorphism | `TheoremA_a_unique` | `TheoremAComplete.lean` |
| (b), (c) for `G` | `TheoremA_b_G`, `TheoremA_c_G` | `TheoremAComplete.lean` |
| Theorem A from Corollary T | `theoremA_of_corollaryT` | `TheoremAProof.lean` |
| proof of Theorem A (§8): parts and core step | `theoremA_a_proof`, `theoremA_b_proof`, `theoremA_c_proof`, `theoremA_d_proof`, `listed_of_normalForm`, `twinQuotient_data` | `TheoremAProof.lean` |
| statement with [LPR, Theorem 1.2] as an explicit hypothesis (superseded) | `TheoremA`, `LPR_Theorem_1_2`, `theoremA`, `corollaryT_of_LPR` | `TheoremA.lean`, `TheoremAProof.lean` |
| classes (A)–(X), conditions (i), (ii) | `IsListed`, `ClsA` … `ClsX`, `CondI`, `CondII` | `TheoremA.lean` |

### Section 2: preliminaries

| paper | Lean name | file |
|---|---|---|
| definitions: MTF, twins, blow-up, twin quotient, `P_H`, positive point, normal form | `IsMTF`, `TwinFree`, `blowup`, `IsBlowupOf`, `twinQuotient`, `InP`, `PosPoint`, `IntAdmissible`, `NormalForm` | `Defs.lean` |
| MTF = maximal triangle-free | `isMTF_iff_maximal` | `Basic.lean` |
| Lemma 2.1 (twin quotient) | `blowup_isMTF`, `twinQuotient_twinFree`, `twinQuotient_isMTF`, `isBlowupOf_twinQuotient`, `twinQuotient_unique` | `Basic.lean`, `Prelim.lean` |
| Definitions 2.2, 2.3 (`D_k`, near-frames, frames); violating `D_k` ⇔ near-frame | `PropD`, `IsNearFrame`, `IsFrame`, `not_propD_iff_nearFrame` | `Defs.lean`, `Prelim.lean` |
| Lemma 2.4 (counting), identity (C) | `counting` | `Basic.lean` |
| Lemma 2.5 (parity) | `IsFrame.even` | `Basic.lean` |
| Lemma 2.6 (order two) | `frame_two_iff` | `Hex2.lean` |
| Lemma 2.7 (from `D_4` to frames) | `lemma_3_5`, `lemma_3_5'` | `Prelim.lean`, `Hex2.lean` |
| Definitions 2.8, 2.9 (Andrásfai, Vega graphs) | `andrasfai`, `vega` | `Families.lean` |
| Andrásfai graphs, all `k` | `andrasfai_isMTF`, `andrasfai_twinFree`, `andrasfai_colorable`, `andrasfai_chromaticNumber`, `andrasfai_isAbove` | `Andrasfai.lean` |
| Proposition B.1 (Vega graphs, all `i ≥ 2`) | `vega_isMTF`, `vega_twinFree`, `vega_chromaticNumber`, `vega_isAbove` | `Vega4.lean`, `Vega5.lean` |
| `t* > 1/3` gives a blow-up with `δ = n/3` | `tight_of_isAbove` | `Tight.lean` |

### Section 3: the families

| paper | Lean name | file |
|---|---|---|
| Definition 3.1 (towers, strict towers) | `tower`, `IsTowerDatum`, `Admissible`, `IsStrictTower` | `Tower.lean` |
| fat word graphs, `L1`–`L6`, `F_r(0120)`, `F_r(01201)`, `X16` | `fatWord`, `L1` … `L6`, `F0120`, `F01201`, `X16` | `Families.lean` |
| Table 1: agreement with the graph6 strings | `L1_iso_g6` … `L6_iso_g6`, `X16_iso_g6`, `F0120_1_iso_g6`, … | `CertsSporadic.lean`, `CertsX16.lean`, `CertsFamilies.lean` |
| `F_r(0120)`, `F_r(01201)` for all `r ≥ 1`: orders, twin-free, MTF, `χ = 4`, positive point, every point has a vertex of degree `1/3` | `F0120_card`, `F01201_card`, `F0120_boundary4`, `F01201_boundary4` | `FamiliesAll.lean`, `FamiliesAll2.lean` |

### Section 4: Theorem B (3-colourable case)

| paper | Lean name | file |
|---|---|---|
| Lemma 4.1 (order lemma) | `lemma_4_1` | `OrderLemma.lean` |
| Lemma 4.2 (run words) | `lemma_4_2` | `RunWords.lean` |
| Lemma 4.3 (rotating hexagons) | `IsRotatingHex.isFrame`, `IsRotatingHex.isStrictHexFrame` | `Rotating.lean` |
| Lemma 4.4 (`Γ_k` has no induced 6-cycle) | `andrasfai_no_induced_hexagon` | `Andrasfai.lean` |
| Theorem B (1) | `theoremB1_xor` | `Andrasfai.lean` |
| Theorem B (2) | `theoremB2`; forward direction `theoremB_forward` | `Andrasfai.lean`, `RunWords.lean` |
| Theorem B (3) | `strict_tower_converse` (`tower_posPoint_iff`, `tower_hex_forced`) | `Tower.lean` |
| Theorem B, "Consequently" | `classification_three_colourable`, `IsStrictTower.tight` | `ThreeColourable.lean` |

### Sections 5–6: Theorem C

| paper | Lean name | file |
|---|---|---|
| Lemmas 5.1, 5.2 (structure around a hexagon frame) | `HexFr` and its lemmas (`HexFr.F3`, `HexFr.F4`, `HexFr.E2`, …) | `HexStructure.lean` |
| Lemma 5.3 (colourings) | `HexFr.colorable3`, `HexFr.colorable4` | `HexStructure.lean` |
| Lemma 5.4 (staircase) | `HexFr.staircase` | `HexStructure2.lean` |
| Lemma 5.5 (`2K_2`) | `HexFr.lemma_5_5` | `HexStructure2.lean` |
| Proposition 5.6 (non-chain position) | `HexFr.prop_6_1` | `Prop6.lean` |
| Lemma 5.7 (port order) | `HexFr.lemma_7_1` | `Sec7a.lean` |
| Lemma 5.8 (groups) | `PortOrd.run`, `S7.port_unique` | `Sec7b.lean`, `Sec7c.lean` |
| Lemma 5.9 (path triples) | `HexFr.lemma_7_3` | `Sec7b.lean` |
| Lemma 5.10 (a frame through two groups) | `S7.frame_7_4`, `S7.one_fat` | `Sec7c.lean` |
| Lemma 5.11 (one group) | `S7.lemma_7_5` | `Sec7c.lean` |
| Proposition 5.12 (two or three fat positions) | `S7s.three_groups`, `S7s.two_fat` | `Sec7f.lean`, `Sec7i.lean` |
| Lemma 5.13 | `S7.lemma_7_7` | `Sec7d.lean` |
| Proposition 5.14 (one fat position) | `F1201_iso` (a), `S7s.classify` | `Sec7h.lean`, `Sec7i.lean` |
| Theorem 5.15 = Theorem C (1) | `theorem_7_9`, `theoremC1`, `theorem_7_9_chi` | `Theorem79.lean` |
| Fact 6.1 = C1 | `fact_8_1` | `C1Thm.lean` |
| Lemma 6.2 (types) | `f4data_of_frame`, `F4Data.card_T`, `F4Data.T_indep`, … | `Theorem87.lean`, `Sec8a.lean` |
| Lemma 6.3 (separators) | `SplitPair.shape`, `SplitPair.partner` | `Sec8a.lean` |
| Lemma 6.4 (the hexagon `Q°`) | `SplitPair.hexQ` | `Sec8a.lean` |
| Corollary 6.5 (modes) | `SplitPair.mode` | `Sec8a.lean` |
| Lemma 6.6 (Chvátal frames) | `chv_adj_iff`, `chv_T_inj`, `chvIso` | `C5R4.lean` |
| Theorem 6.7 = Theorem C (2) | `theorem_8_7`, `theoremC2` | `Theorem87.lean` |
| Theorem C | `theoremC` | `Theorem87.lean` |

### Section 7 and Appendix A: Corollary T

| paper | Lean name | file |
|---|---|---|
| Corollary T | `corollaryT : CorollaryT` | `VegaFinal.lean` (statement in `TheoremAProof.lean`) |
| Theorem 7.1, Corollary 7.2 | `V1.theoremV1`, `V1.corollaryV1'` | `V1.lean` |
| Lemma 7.3 (Grötzsch extraction) | `lemmaG` | `LemmaG.lean` |
| Theorem M | `theoremM` | `VegaFinal.lean` |
| A.1: `D_m` on labels; copies and twins, Lemmas A.1, A.2 | `dm_labels`, `labelCert`; `NG.Hom`, `NG.Tw`, `NG.Tw.trans`, … | `Labels.lean`, `Copies.lean` |
| Lemma A.3 (cube lemma) | `cube_free`, `cube` | `Tools.lean` |
| Lemma A.4 (N lemma) | `lemmaN` | `Tools.lean` |
| Lemma A.5 (beautiful lemma) | `lemmaB` | `Grotzsch.lean` |
| Lemmas A.6–A.15 | `G5` … `G14` | `Grotzsch2.lean` |
| Lemma A.16 (isomorphisms) | `sig_iso`, `tau0_iso`, `tau1_iso`, `rho_iso` | `VegaAut.lean` |
| Lemma A.18 | `V15` | `VegaV15.lean` |
| Lemmas A.19, A.20 | `V16a`, `V16b`, `V17a`, `V17b`, `V19a`, `V19b`, `V20a`, `V20b` | `VegaCopies.lean` |
| Lemmas A.21, A.22 | `V18`, `V21` | `VegaGrow.lean` |
| Lemmas A.23, A.24 (Corollary A.25 is used inline) | `V22_1`, `V22_2`, `V23` | `VegaSmall.lean` |
| Lemma A.26 | `V25` | `VegaV15.lean` |
| Lemma A.27 | `W26xy`, `W26RG`, `W26GB`, `W26RB` | `VegaTwin.lean` |
| Lemma A.28 (insertion) | `V1.lemmaI_adj`, `V1.lemmaI_1`, `V1.lemmaI_k1`, `V1.lemmaI_r`, `V1.lemmaI_new` | `Tools.lean` |
| Lemma A.29 | `W27RG`, `W27GB`, `W27RB` | `VegaTwin.lean` |
| Lemma A.30 (twin lemma) | `W28`, `R1` | `VegaTwin.lean` |
| Claims A.31–A.34 | `A30`, `A31`, `A32`, `A33R`, `A33G`, `A33B` | `VegaAttach.lean` |
| Claims A.35–A.38 | `A34`, `A35`, `A36`, `A37R`, `A37G'`, `A37B'` | `VegaAttach2.lean` |
| Claims A.39–A.44 | `A38`, `A39`, `A40`, `A41`, `A42`, `A43b`, `A43c` | `VegaAttach3.lean` |
| Lemma A.45 (attachment lemma) | `A29` | `VegaAttach3.lean` |

### Section 9: Problem 4 and further consequences

| paper | Lean name | file |
|---|---|---|
| readings (L) and (E) | `LPR_Problem4`, `LiLi_Problem4` | `Problem4.lean` |
| Corollary D: counterexamples exist (`G15`) | `not_LPR_Problem4`, `G15_not_AV` (facts on `G15`: `G15_isMTF`, `G15_chi`, `G15_minDeg`, `G15_blowup`) | `Problem4.lean`, `TheoremAProof.lean`, `CertsX16.lean` |
| Corollary D: all counterexamples (blow-ups of (T), (S), (F), (X) with a vertex of degree `> n/3`) | `LPR_Problem4_counterexamples` | `Problem4.lean` |
| Proposition 9.1 (no regular weighting on `F_r`), all `r` | `F0120_no_regular`, `F01201_no_regular` | `FamiliesAll2.lean` |
| Proposition 9.9 (cube obstruction) | `propD_of_isAbove`, `vega_no_cubePat`, `not_embed_vega_of_cubePat`, `not_blowup_vega_of_cubePat` | `Problem4Cube.lean` |
| Corollary 9.10 (`Q_3`, `K`, `H_15`) | `Q3_not_induced_vega`, `K12_not_induced_vega`, `H15_not_blowup_vega`, `H15_isMTF` | `Problem4Cube.lean` |
| Proposition 9.11 for `L_2` (type argument) | `tyOK_VA`, `C.L2_noType`, `L2G_noType`; search with soundness `P4.noSol_sound` | `Problem4.lean`, `P4Search.lean` |
| Theorem E (1), (2): `H_15` and `G_21` are counterexamples | `not_LiLi_Problem4_H15`; `G21_counterexample`, `G21_not_vega`, `G21_not_andrasfai`, `not_LiLi_Problem4` | `Problem4Cube.lean`, `Problem4.lean` |
| Theorem E (3): `Q_3` is a counterexample | `not_LiLi_Problem4_Q3` | `Problem4Cube.lean` |

### Section 10 and Appendix C: the finite computations

| paper | Lean name | file |
|---|---|---|
| C1 (Fact 6.1): the twelve 4-regular triangle-free graphs on 12 vertices | `fact_8_1`: search `c1dfs` and its completeness `c1_complete`, normal-form labelling `exists_normal`, kernel run `c1_ok` | `C1Search.lean`, `C1Norm.lean`, `C1Cover.lean`, `CertsC1.lean`, `C1Chunks/*.lean`, `C1Thm.lean` |
| C2, C3: the fat word graphs (99 words: not MTF / no positive point / isomorphism) | `c2_main`, `c2tab_ok`, `certOK_sound` | `C2Check.lean`, `CertsC2.lean` |
| C4: `F_s(0120)`, `F_s(01201)` | replaced by the proofs for all `r` (Section 3 above) | `FamiliesAll.lean`, `FamiliesAll2.lean`, `CertsFamilies.lean` |
| C5: variants of `R0`–`R3`, `R5`–`R11` | `c5_all` (`c5_R0` … `c5_R11`), checker `c5var`, `c5var_sound` | `C5Check.lean`, `CertsC5Data.lean`, `C5/R*.lean`, `Theorem87.lean` |
| C5: the 256 graphs `D(𝒫)` of `R4` (2 ≅ `X16`, 81 with a hexagon frame, 173 without positive point) | `r4tab_ok`, `cert4OK_sound` | `CertsC5R4.lean`, `C5R4.lean` |
| C6: `L1`–`L6`, `X16` twin-free, MTF, 4-chromatic, positive point, every point has a vertex of degree `1/3` | `L1_boundary4` … `L6_boundary4`, `X16_boundary4` (`IsBoundary4`) | `CertsSporadic.lean`, `CertsX16.lean`, `Basic.lean` |

## Files

All files are in `ZoomN3/`. `ZoomN3.lean` imports all of them except `Axioms.lean`.

* **Definitions and basics.** `Defs.lean` (all notions of §§2–3), `Basic.lean` (first lemmas:
  MTF, blow-ups, counting, parity), `Cert.lean` (Boolean checkers with soundness: colourings,
  `ext3` exhaustive 3-colouring search, frames), `Families.lean` (Andrásfai, Vega, fat word
  graphs, `L1`–`L6`, `F_r`, `X16`, graph6), `Examples.lean`, `Prelim.lean` and `Hex2.lean`
  (Lemmas 2.1, 2.6, 2.7), `Tight.lean`.
* **Families for all parameters.** `Andrasfai.lean`; `NameGraph.lean`, `Vega.lean`–`Vega5.lean`
  (Vega graphs, all `i ≥ 2`); `FatWordGen.lean`, `FamiliesAll.lean`, `FamiliesAll2.lean` (`F_r`,
  all `r ≥ 1`).
* **Certificates (generated by `scripts/`).** `CertsSporadic.lean`, `CertsFamilies.lean`,
  `CertsX16.lean`, `CertsAV.lean` (sanity checks of the Andrásfai and Vega definitions for small
  parameters), `CertsC1Data.lean`, `CertsC1.lean`, `C1Chunks/C0.lean` … `C78.lean`, `CertsC2.lean`,
  `CertsC5Data.lean`, `C5/R*.lean`, `CertsC5R4.lean`.
* **Theorem B.** `OrderLemma.lean`, `RunWords.lean`, `Rotating.lean`, `StrictFrame.lean`,
  `TheoremB.lean` (intermediate form with Lemma 4.2 as a hypothesis), `Tower.lean`,
  `ThreeColourable.lean`.
* **Theorem C (1).** `HexStructure.lean`, `HexStructure2.lean`, `Prop6.lean`,
  `Sec7a.lean`–`Sec7i.lean`, `C2Check.lean`, `Theorem79.lean`.
* **Theorem C (2).** `C1Defs.lean`, `C1Search.lean`, `C1Norm.lean`, `C1Cover.lean`, `C1Thm.lean`,
  `Sec8a.lean`, `C5Check.lean`, `C5R4.lean`, `Theorem87.lean`.
* **Corollary T.** `V1.lean`, `Labels.lean`, `LemmaG.lean`, `Tools.lean`, `Grotzsch.lean`,
  `Grotzsch2.lean`, `Copies.lean`, `VegaCopies.lean`, `VegaAut.lean`, `VegaGrow.lean`,
  `VegaSmall.lean`, `VegaV15.lean`, `VegaTwin.lean`, `VegaAttach.lean`–`VegaAttach3.lean`,
  `VegaFinal.lean`.
* **Theorem A.** `TheoremA.lean` (statements), `TheoremAProof.lean`, `TheoremAComplete.lean`.
* **Problem 4.** `P4Search.lean`, `Problem4.lean`, `Problem4Cube.lean`.
* **Axioms.** `Axioms.lean` (not built by `lake build`) and its output `../axioms.log`.
