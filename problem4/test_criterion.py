"""Tests of the embedding criterion (Proposition 9.6 of the paper) as implemented in rlib.prop1_all, against plain
brute-force induced-subgraph search in Vega graphs (rlib.find_induced), and of Lemma 9.7:
(0) Lemma 9.7: Upsilon_i^{00} - T_t = Upsilon_{i-1}^{00} under the order-preserving relabelling, 3 <= i <= 15, all t;
(1) 300 random induced subgraphs of Upsilon_i^{00} (1 <= i <= 6, 3..11 vertices): all accepted by the criterion,
    and every certificate is turned into an explicit embedding and checked (rlib.realise);
(2) 400 random triangle-free graphs on 5..10 vertices: the criterion agrees with brute force over
    1 <= i <= max(2, n+1), which is complete by Corollary 9.8.
Uses only rlib.py (independent of common.py / vemb.py).  Fixed random seed.
usage: python3 test_criterion.py > test_criterion.out"""
import random
from rlib import *
random.seed(20261219)
# (0) deletion lemma check: Upsilon_i - T_t == Upsilon_{i-1} under order-preserving relabelling
for i in range(3, 16):
    G, lab = vega(i); H, labH = vega(i - 1)
    for t in range(i - 1):
        T = {t, t + i, t + 2 * i}
        keep = [k for k, l in enumerate(lab) if l not in T]
        Gs = induced(G, keep)
        inner = [lab[k] for k in keep if not isinstance(lab[k], str)]
        rho = {l: r for r, l in enumerate(sorted(inner))}
        target = [labH.index(rho[lab[k]]) if not isinstance(lab[k], str) else labH.index(lab[k]) for k in keep]
        assert all(bool(Gs[p] >> q & 1) == bool(H[target[p]] >> target[q] & 1) for p in range(len(keep)) for q in range(len(keep)))
print("deletion lemma verified 3<=i<=15")
def brute(H, imax):
    for i in range(1, imax + 1):
        G, _ = vega(i)
        if find_induced(H, G): return i
    return None
# (1) positives
npos = 0
for trial in range(300):
    i = random.randint(1, 6); G, lab = vega(i)
    k = random.randint(3, min(11, len(G)))
    S = random.sample(range(len(G)), k); H = induced(G, S)
    r = prop1_all(H, first=True)
    assert r, ("positive missed", i, S)
    realise(H, r[0]); npos += 1
print("positives (random induced subgraphs of Upsilon_i, i<=6):", npos, "all accepted and realised")
# (2) random triangle-free graphs: compare with brute force up to i = n+1 (index-reduction bound)
stats = {'emb': 0, 'non': 0}
for trial in range(400):
    n = random.randint(5, 10); p = random.choice([0.3, 0.4, 0.5])
    A = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if random.random() < p and not (A[u] & A[v]):
                A[u] |= 1 << v; A[v] |= 1 << u
    assert triangle_free(A)
    r = bool(prop1_all(A, first=True))
    b = brute(A, max(2, n + 1)) is not None
    assert r == b, (edges(A), r, b)
    stats['emb' if r else 'non'] += 1
print("random triangle-free graphs n=5..10: agree on all 400;", stats)
