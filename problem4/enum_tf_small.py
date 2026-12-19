"""Minimality part of Theorem E(3) of the paper (reading (E), graphs not necessarily maximal), WITHOUT Theorem A:
generate all triangle-free graphs on n <= NMAX vertices up to isomorphism (vertex augmentation: a new vertex joined to
an independent set; canonical forms by canon2.canon), keep those with delta >= n/3 and a vertex of degree > n/3, and
test their twin quotients by the embedding criterion (Proposition 9.6, rlib.prop1_all; positive answers are realised
as explicit embeddings and checked).  Expected: counts 1, 2, 3, 7, 14, 38, 107, 410, 1897, 12172 for n = 1..10
(OEIS A006785); no counterexample for n <= 7, only Q3 for n = 8, two each for n = 9, 10.
(partB_search.py is the second, Theorem-A-based search; it agrees for n <= 11.)
usage: python3 enum_tf_small.py NMAX      (enum_tf_small.out: NMAX = 10, about 4 min)"""
import sys, time
from rlib import *
from canon2 import canon
if len(sys.argv) != 2: sys.exit(__doc__)
NMAX = int(sys.argv[1])
Q3 = from_edges(8, [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < u ^ (1 << b)])
cQ3 = canon(Q3)
level = {canon([0]): [0]}
print("n=1: triangle-free graphs 1", flush=True)
emb_cache = {}
def embeddable(Q):
    c = canon(Q)
    if c not in emb_cache:
        r = prop1_all(Q, first=True)
        emb_cache[c] = bool(r)
        if r: realise(Q, r[0])
    return emb_cache[c]
for n in range(2, NMAX + 1):
    t = time.time(); new = {}
    for G in level.values():
        m = n - 1
        for X in range(1 << m):
            # X independent
            if any((X >> u & 1) and (G[u] & X) for u in range(m)): continue
            H = [G[u] | ((X >> u & 1) << m) for u in range(m)] + [X]
            c = canon(H)
            if c not in new: new[c] = H
    level = new
    cnt = 0; ces = []
    for H in level.values():
        d = [deg(H, v) for v in range(n)]
        if 3 * min(d) >= n and 3 * max(d) > n:
            cnt += 1
            Q = twin_quotient(H)
            if not embeddable(Q): ces.append(H)
    print(f"n={n}: triangle-free graphs {len(level)}, with delta>=n/3 and Delta>n/3: {cnt}, counterexamples: {len(ces)}  ({time.time()-t:.1f}s)", flush=True)
    for H in ces:
        Q = twin_quotient(H)
        print("   G graph6", g6_encode(H), "edges", edges(H), " quotient order", len(Q), "degrees", sorted(set(deg(H, v) for v in range(n))),
              "MTF", is_mtf(H), "isomorphic to Q3", canon(H) == cQ3)
