"""Independent enumeration of all MTF graphs G on n vertices with delta(G) >= n/3 and a vertex of degree > n/3
(n <= NMAX), used for Theorem E(2) of the paper (least order 15, unique: H15), argument (i).
Via a vertex v of maximum degree D: X = N(v) independent, M = V - N[v]; for x in X, N(x) = {v} + I_x with I_x a
MAXIMAL independent set of G[M] (MTF: every m in M - I_x needs a common neighbour with x, which must lie in I_x).
So G is given by a triangle-free graph G[M] on n-1-D vertices and a multiset of D maximal independent sets.
Neither Theorem A nor the census is used.  Then: twin quotient, embedding test by Proposition 9.6 (rlib.prop1_all;
positive answers are realised as explicit embeddings and checked).  Graphs are counted by the key
(isomorphism class of the twin quotient, multiset of class sizes); this is an isomorphism invariant but not a
complete one, so the counts are not numbers of isomorphism classes.  The counterexample test depends only on the
quotient, so the list of counterexamples is complete.
Every counterexample (twin quotient does not embed) is printed with its graph6 string and compared with
H15 = N]CaC?rr?mDWROb_?Fw.
usage: python3 enum_mtf.py NMAX [NMIN]      (enum_mtf.out: NMAX = 15, a few seconds)"""
import sys, time
from itertools import combinations
from rlib import *
from canon2 import canon

def tf_graphs(NM):
    lev = {canon([0]): [0]}; out = {0: [[]], 1: [[0]]}
    for n in range(2, NM + 1):
        new = {}
        for G in lev.values():
            m = n - 1
            for X in range(1 << m):
                if any((X >> u & 1) and (G[u] & X) for u in range(m)): continue
                H = [G[u] | ((X >> u & 1) << m) for u in range(m)] + [X]
                c = canon(H)
                if c not in new: new[c] = H
        lev = new; out[n] = list(new.values())
    return out

def mis(G):
    k = len(G); res = []
    for S in range(1 << k):
        if any((S >> u & 1) and (G[u] & S) for u in range(k)): continue
        dom = S
        for u in range(k):
            if S >> u & 1: dom |= G[u]
        if dom == (1 << k) - 1: res.append(S)
    return res

def run(n, TF, emb_cache, found):
    d = -(-n // 3)
    total = 0
    for D in range(n // 3 + 1, n - d + 1):          # D = maximum degree > n/3, and D <= n - delta
        k = n - 1 - D
        if k < 0: continue
        for GM in TF[k]:
            degM = [deg(GM, u) for u in range(k)]
            if any(dm > D for dm in degM): continue
            cands = [S for S in mis(GM) if d - 1 <= bin(S).count('1') <= D - 1]
            # choose multiset of D sets (indices nondecreasing), c(m) <= D - degM(m), finally c(m) >= max(1, d - degM(m))
            cap = [D - degM[u] for u in range(k)]
            need = [max(1, d - degM[u]) for u in range(k)]
            cnt = [0] * k; chosen = []
            def rec(start, left):
                nonlocal total
                if left == 0:
                    if any(cnt[u] < need[u] for u in range(k)): return
                    # build G: 0 = v, 1..D = X, D+1.. = M
                    N = 1 + D + k; A = [0] * N
                    def add(p, q): A[p] |= 1 << q; A[q] |= 1 << p
                    for j in range(D): add(0, 1 + j)
                    for u in range(k):
                        for w in range(u + 1, k):
                            if GM[u] >> w & 1: add(1 + D + u, 1 + D + w)
                    for j, S in enumerate(chosen):
                        for u in range(k):
                            if S >> u & 1: add(1 + j, 1 + D + u)
                    if not is_mtf(A): return
                    dg = [deg(A, x) for x in range(N)]
                    if max(dg) != D or 3 * min(dg) < n: return
                    total += 1
                    if 3 * max(dg) > n:
                        Q = twin_quotient(A); cq = canon(Q)
                        mult = {}
                        for x in range(N): mult[A[x]] = mult.get(A[x], 0) + 1
                        c = (cq, tuple(sorted(mult.values())))   # key: quotient + multiset of class sizes (G's up to this key)
                        if c in found: return
                        if cq not in emb_cache:
                            r = prop1_all(Q, first=True)
                            if r: realise(Q, r[0])
                            emb_cache[cq] = bool(r)
                        found[c] = (A, Q, emb_cache[cq])
                    return
                # remaining capacity pruning
                for t in range(start, len(cands)):
                    S = cands[t]
                    if any((S >> u & 1) and cnt[u] >= cap[u] for u in range(k)): continue
                    for u in range(k):
                        if S >> u & 1: cnt[u] += 1
                    chosen.append(S)
                    rec(t, left - 1)
                    chosen.pop()
                    for u in range(k):
                        if S >> u & 1: cnt[u] -= 1
            rec(0, D)
    return total

H15 = 'N]CaC?rr?mDWROb_?Fw'

if __name__ == '__main__':
    if not 2 <= len(sys.argv) <= 3: sys.exit(__doc__)
    NMAX = int(sys.argv[1]); NMIN = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    t0 = time.time()
    TF = tf_graphs(max(0, NMAX - 2 - NMAX // 3))
    print("triangle-free graph counts by order:", {k: len(v) for k, v in TF.items()}, f"({time.time()-t0:.0f}s)", flush=True)
    emb = {}; cH15 = canon(g6_decode(H15)); summary = {}
    for n in range(NMIN, NMAX + 1):
        found = {}; t = time.time()
        run(n, TF, emb, found)
        ces = [(A, Q) for A, Q, e in found.values() if not e]
        summary[n] = len(ces)
        print(f"n={n}: MTF graphs with delta>=n/3 and Delta>n/3 (distinct (quotient, class-size multiset) keys): {len(found)}; not blow-ups of any Andrasfai or Vega graph, empty classes allowed (E-max): {len(ces)} ({time.time()-t:.0f}s)", flush=True)
        for A, Q in ces:
            print("    G graph6", g6_encode(A), "degs", sorted(deg(A, v) for v in range(n)), "quotient order", len(Q),
                  "quotient degs", sorted(deg(Q, v) for v in range(len(Q))))
            print("    G isomorphic to H15 =", H15, ":", canon(A) == cH15)
    print("counterexamples per n:", summary)
