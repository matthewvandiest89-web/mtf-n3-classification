"""Independent generation of all strict towers with at most KMAX lights (n <= KMAX + 6), without nauty:
all tower data (L, p) with p onto Z_3 and class sizes k0 <= k1 <= k2 (S_3 acts on p by hexagon symmetries),
(T1)-(T4), admissible weighting (LP, scipy, float -- only used to select the strict ones), dedupe by isomorphism.
For each strict tower H we test the conditions of Theorem 9.12 of the paper (all exact):
  (a) H embeds (induced in some Vega graph)                          (vemb)
  (b) H has no induced Q3
  (c) H has no induced K (K = K_+ of check_K.py)
  (d) (L, p) is ordered (no rotating hexagon) for the generating frame (acyclicity)
  (e) H is induced in Upsilon_j^{00} - {x, y}                        (vemb restricted to hexagon labels)
and whether some admissible weighting has slack (LP, float), and the number of strict frames.
usage: python3 towers_gen.py KMAX        (towers_gen.out: KMAX = 8, about 15 s)"""
import sys, itertools, time
import numpy as np
from scipy.optimize import linprog
from common import *
from vemb import vega_embeddings, _acyclic_order
from check_K import K
from towers_census import strict_frames

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
KG = K(1)
Q3 = from_edges(8, [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < u ^ (1 << b)])

def tower_graph(k, Ladj, p):
    E = [(t, (t + 1) % 6) for t in range(6)]
    for m in range(k):
        E += [(6 + m, p[m]), (6 + m, p[m] + 3)]
        E += [(6 + m, 6 + u) for u in range(k) if Ladj[m] >> u & 1 and m < u]
    return from_edges(6 + k, E)

def lp_admissible(k, Ladj, p, slack_at=None):
    """max eps s.t. mu >= eps, lambda - 2 mu_k + eps <= 1/3, (T6); with slack_at=m: maximise the T6 surplus at m."""
    nv = k + 1
    A, b = [], []
    for m in range(k):
        row = [0.0] * nv; row[m] = -1; row[k] = 1; A.append(row); b.append(0)        # eps - mu_m <= 0
    for c in range(3):
        row = [1.0] * k + [1.0]
        for m in range(k):
            if p[m] == c: row[m] -= 2
        A.append(row); b.append(1 / 3)
    for m in range(k):
        row = [1.0] * k + [0.0]
        for u in range(k):
            if p[u] == p[m]: row[u] -= 2
            if Ladj[m] >> u & 1: row[u] -= 1
        A.append(row); b.append(0)
    if slack_at is None:
        cobj = [0.0] * k + [-1.0]
        r = linprog(cobj, A_ub=A, b_ub=b, bounds=[(0, 1)] * nv, method='highs')
        return r.status == 0 and -r.fun > 1e-9
    # require eps >= 1e-6 (positive point) and maximise surplus at m
    m = slack_at
    cobj = [0.0] * nv
    for u in range(k):
        if Ladj[m] >> u & 1: cobj[u] -= 1
        cobj[u] += 1
        if p[u] == p[m]: cobj[u] -= 2
    r = linprog(cobj, A_ub=A, b_ub=b, bounds=[(0, 1)] * k + [(1e-6, 1)], method='highs')
    return r.status == 0 and -r.fun > 1e-9

def main():
    global KMAX
    reps = {}
    t0 = time.time()
    for k in range(3, KMAX + 1):
        for k0 in range(1, k + 1):
            for k1 in range(k0, k + 1):
                k2 = k - k0 - k1
                if k2 < k1: continue
                p = [0] * k0 + [1] * k1 + [2] * k2
                pairs = [(u, v) for u in range(k) for v in range(u + 1, k) if p[u] != p[v]]
                for mask in range(1 << len(pairs)):
                    L = [0] * k
                    for j, (u, v) in enumerate(pairs):
                        if mask >> j & 1: L[u] |= 1 << v; L[v] |= 1 << u
                    ok = True
                    for u, v in pairs:
                        if L[u] >> v & 1:
                            if L[u] & L[v]: ok = False; break          # triangle
                        elif not (L[u] & L[v]): ok = False; break      # (T3)
                    if not ok: continue
                    if any(p[u] == p[v] and L[u] == L[v] for u in range(k) for v in range(u + 1, k)): continue  # (T4)
                    if not lp_admissible(k, L, p): continue
                    H = tower_graph(k, L, p)
                    key = (6 + k, tuple(sorted(deg(H, v) for v in range(6 + k))))
                    if any(is_iso(R, H) is not None for R, _ in reps.get(key, [])): continue
                    reps.setdefault(key, []).append((H, (k, L, p)))
        print('lights <= %d done, %d strict towers so far, %.0fs' % (k, sum(map(len, reps.values())), time.time() - t0), flush=True)

    bad = 0; stats = {}
    for key in sorted(reps):
        for H, (k, L, p) in reps[key]:
            a = bool(vega_embeddings(H))
            b = not induced_embeddings(Q3, H)
            c = not induced_embeddings(KG, H)
            col = {6 + m: p[m] for m in range(k)}
            d = _acyclic_order(H, list(col), col) is not None or \
                _acyclic_order(H, list(col), {v: (-x) % 3 for v, x in col.items()}) is not None
            e = bool(vega_embeddings(H, restrict_outer=['a', 'v', 'c', 'u', 'b', 'w']))
            nfr = len(strict_frames(H)) // 2
            sl = any(lp_admissible(k, L, p, slack_at=m) for m in range(k))
            if not (a == b == c == d == e): bad += 1; print('THEOREM 9.12 VIOLATED', g6_encode(H) if 'g6_encode' in dir() else H)
            s = stats.setdefault(6 + k, [0, 0, 0, 0, 0, 0])
            s[0] += 1; s[1] += a; s[2] += (not a); s[3] += (not a) and sl; s[4] += (nfr == 1) == a; s[5] += (a and sl)
    for n in sorted(stats):
        s = stats[n]
        print('n=%2d strict towers %3d | Vega-embeddable %3d | not embeddable %3d (with slack %3d) | embeddable&slack %3d | '
              '"exactly one strict frame" <=> embeddable holds for %d/%d' % (n, s[0], s[1], s[2], s[3], s[5], s[4], s[0]))
    print('Theorem 9.12 (a)<=>(b)<=>(c)<=>(d)<=>(e) violations:', bad)


if __name__ == '__main__':
    main()
