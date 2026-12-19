"""Exact slack / no-slack decision at every vertex of the 36 boundary graphs of the census (Section 9.1 of the paper,
the remark on strict towers after the proof of Corollary D; and Section 9.9).

For a graph H with adjacency matrix A put M = 3A - J, so (Mw)_v = 3 d_w(v) - sum(w).  For every vertex v exactly one
of the following exists (Farkas), and the script finds and re-checks it in integer arithmetic:
  (S) an integer point w >= 0 of P_H (Mw >= 0) with (Mw)_v > 0: slack at v is possible;
  (N) an integer vector c >= 0 with c_v > 0 and Mc <= 0, i.e. 3Ac <= (sum c) 1.  Then for every w in P_H,
      0 <= c.(Mw) = w.(Mc) <= 0, so (Mw)_v = 0: d_w(v) = 1/3 on all of P_H (as in Lemma 2.4).
Floating-point LP (scipy) only proposes w or c; the decision is the exact check.  A graph "admits no slack" iff (N)
holds at every vertex; then every blow-up with delta >= n/3 is n/3-regular.  The paper states this for the three
strict towers K@HIbAJdTKZ?, MK???@YVDEskNoro?, OIQ\\T_WAOcCfPM?psFM@q and for L1, L3, L5, L6, X16.
Input: ../computations/out/census_normalform.json.
usage: python3 noslack_exact.py > noslack_exact.out"""
import json
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from common import g6_decode


def rationalise(x, den=10**6):
    """float vector -> list of non-negative integers (common denominator cleared)"""
    q = [max(Fraction(0), Fraction(float(t)).limit_denominator(den)) for t in x]
    L = lcm(*[f.denominator for f in q])
    return [int(f * L) for f in q]


def Mtimes(H, w):
    s = sum(w)
    return [3 * sum(w[u] for u in range(len(H)) if H[v] >> u & 1) - s for v in range(len(H))]


def decide(H, v):
    """('S', w) or ('N', c), exactly checked"""
    k = len(H)
    A = np.array([[1.0 if H[a] >> b & 1 else 0.0 for b in range(k)] for a in range(k)])
    M = 3 * A - np.ones((k, k))
    # (S): maximise (Mw)_v subject to w >= 0, sum w = 1, Mw >= 0
    r = linprog(-M[v], A_ub=-M, b_ub=np.zeros(k), A_eq=[np.ones(k)], b_eq=[1], bounds=[(0, None)] * k, method='highs')
    if r.status == 0 and -r.fun > 1e-9:
        for den in (10**3, 10**6, 10**9):
            w = rationalise(r.x, den)
            Mw = Mtimes(H, w)
            if sum(w) > 0 and all(t >= 0 for t in Mw) and Mw[v] > 0: return 'S', w
    # (N): maximise c_v subject to c >= 0, sum c = 1, Mc <= 0
    r = linprog([-1.0 if u == v else 0.0 for u in range(k)], A_ub=M, b_ub=np.zeros(k), A_eq=[np.ones(k)], b_eq=[1],
                bounds=[(0, None)] * k, method='highs')
    if r.status == 0 and -r.fun > 1e-9:
        for den in (10**3, 10**6, 10**9):
            c = rationalise(r.x, den)
            if c[v] > 0 and all(t <= 0 for t in Mtimes(H, c)): return 'N', c
    raise AssertionError('no exact certificate found at vertex %d' % v)


cen = json.load(open('../computations/out/census_normalform.json'))
noslack = []
nb = 0
for e in cen:
    if e['verdict'] != 'boundary': continue
    nb += 1
    H = g6_decode(e['g6']); k = len(H)
    res = [decide(H, v) for v in range(k)]
    S = [v for v in range(k) if res[v][0] == 'S']
    N = [v for v in range(k) if res[v][0] == 'N']
    print('%-26s n=%2d %-18s slack possible at %2d vertices, exact no-slack certificate at %2d vertices' % (
        e['g6'], k, ','.join(l.split(':')[1] for l in e['labels']), len(S), len(N)), flush=True)
    if not S:
        noslack.append((e['g6'], e['labels']))
print('boundary graphs: %d' % nb)
print('admit no slack (exact certificate at every vertex): %d' % len(noslack))
for g, l in noslack:
    print('   ', g, l)
