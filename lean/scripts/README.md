# Certificate generators

These Python scripts write the generated certificate files in `../ZoomN3/`. They are **not
trusted**. They only propose data (colourings, weightings, frames, isomorphisms, search-tree
splits), and Lean checks every item with `decide +kernel` against a checker whose soundness is
proved. You do not need them to check the proof. They are here so that the certificates can be
reproduced.

| script | writes (in `../ZoomN3/`) | content |
|---|---|---|
| `gen_certs.py` | `CertsSporadic.lean`, `CertsFamilies.lean`, `CertsX16.lean`, `CertsAV.lean` | computation C6 and the base cases of C4: `L1`–`L6`, `X16`, `F_r(0120)`, `F_r(01201)` (`r ≤ 3`), `G15`; small Andrásfai and Vega graphs |
| `gen_c1.py` | `CertsC1Data.lean`, `C1Chunks/C0.lean` … `C78.lean`, `CertsC1.lean` | computation C1 (paper Fact 6.1): the patterns `R0`–`R11`, the split search tree, isomorphisms of the 121 leaves |
| `gen_c2.py` | `CertsC2.lean` | computations C2, C3: one certificate for each of the 99 fat words |
| `gen_c5.py` | `CertsC5Data.lean`, `C5/R*.lean` | computation C5 for the patterns other than `R4` |
| `gen_c5r4.py` | `CertsC5R4.lean` | computation C5 for `R4`: the 256 graphs `D(𝒫)` |

## Running

The scripts need Python 3 with `numpy`, `scipy`, `networkx` and `python-sat`. They import
`lib.py`, `families.py` and `order4.py` from `../../computations/`, and they find that folder and
their output folder from the script's own location, so you can run them from any directory:

```sh
python3 lean/scripts/gen_certs.py
python3 lean/scripts/gen_c1.py
python3 lean/scripts/gen_c2.py
python3 lean/scripts/gen_c5.py
python3 lean/scripts/gen_c5r4.py
```

Each script takes a few seconds and overwrites its output files. On the committed sources the
output is byte-for-byte identical to the committed files, so `git status` stays clean.

The headers and comments of the generated files keep the numbering of an earlier draft of the
paper, because they must stay identical to the generator output: Fact 8.1 = paper Fact 6.1,
Theorem 8.7 = Theorem 6.7, Lemma 8.6 = Lemma 6.6, Propositions 7.6, 7.8 = Propositions 5.12, 5.14,
and "the table in §10" is a table of weightings in that draft (the paper lists positive points
of `P_H` in Table 2). See `../README.md` for the full concordance.
