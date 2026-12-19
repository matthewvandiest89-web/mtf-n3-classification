"""(1) computer check of Lemma 9.7 of the paper (order-preserving relabelling) for 2 <= i <= 30;
(2) sanity tests of the induced-subgraph search;
(3) exhaustive search for L2 in Upsilon_i^{00}, 2 <= i <= HI (cross-check of Proposition 9.11 for L2; complete by
    Corollary 9.8 for HI >= 14).
usage: python3 verify_c.py [HI]        (verify_c.out: HI = 16, about 4 min)"""
import sys, time, random
from common import *

HI = int(sys.argv[1]) if len(sys.argv) > 1 else 16

# (1) reduction lemma: Upsilon_i^{00} - {t, t+i, t+2i} equals Upsilon_{i-1}^{00} under the order-preserving
#     relabelling of the inner vertices (outer labels fixed), for every 0 <= t <= i-2.
for i in range(2, 31):
    V, lab = vega(i, 0, 0); W, labW = vega(i - 1, 0, 0)
    EW = edgeset(W, labW)
    for t in range(i - 1):
        dele = {t, t + i, t + 2 * i}
        keep = [p for p in range(len(V)) if lab[p] not in dele]
        inner = [lab[p] for p in keep if isinstance(lab[p], int)]
        ren = {a: r for r, a in enumerate(inner)}
        D = induced(V, keep)
        labD = [ren[lab[p]] if isinstance(lab[p], int) else lab[p] for p in keep]
        assert edgeset(D, labD) == EW, (i, t)
print('(1) reduction lemma verified (labelled equality) for 2 <= i <= 30 and all 0 <= t <= i-2')

# also for the variants: Upsilon_i^{mu nu} is an induced subgraph of Upsilon_i^{00} (by construction) -- check labels
for i in range(2, 10):
    V, lab = vega(i, 0, 0); EV = edgeset(V, lab)
    for mu in (0, 1):
        for nu in (0, 1):
            A, la = vega(i, mu, nu)
            assert edgeset(A, la) == {e for e in EV if e <= set(la)}
print('    Upsilon_i^{mu nu} = Upsilon_i^{00} minus vertices, as induced subgraphs (i <= 9)')

# (2) sanity: random induced subgraphs of Vega graphs must be found; Groetzsch = Upsilon_2^{11}
random.seed(1)
for trial in range(40):
    i = random.randint(2, 7); V, lab = vega(i, 0, 0)
    S = random.sample(range(len(V)), random.randint(5, min(14, len(V))))
    F = induced(V, S)
    perm = list(range(len(S))); random.shuffle(perm)
    Fp = [0] * len(S)
    for a in range(len(S)):
        for b in range(len(S)):
            if F[a] >> b & 1: Fp[perm[a]] |= 1 << perm[b]
    e = induced_embeddings(Fp, V); assert e and check_induced(Fp, V, e[0])
# negative sanity: C_7 is not an induced subgraph of C_5 = Gamma_2; positive 4-chromatic sanity: F_1(0120) in Upsilon_i, i=3..6
C5 = from_edges(5, [(j, (j + 1) % 5) for j in range(5)])
assert not induced_embeddings(from_edges(7, [(j, (j + 1) % 7) for j in range(7)]), C5)
F1 = twin_quotient(g6_decode('N?Kuf?MwMWCPCTCXX_W'))[0]
assert not induced_embeddings(F1, vega(2, 0, 0)[0]) and all(induced_embeddings(F1, vega(i, 0, 0)[0]) for i in range(3, 7))
print('(2) search sanity tests passed (40 random induced subgraphs found)')

# (3) exhaustive search
L2 = g6_decode('MsaAR@g[@cA{BU@{?')
for i in range(2, HI + 1):
    t0 = time.time(); V, lab = vega(i, 0, 0)
    e = induced_embeddings(L2, V)
    print('(3) L2 induced in Upsilon_%d^{00} (%d vertices): %s   %.1fs' % (i, len(V), bool(e), time.time() - t0), flush=True)
    if e: print('    embedding', [lab[x] for x in e[0]])
