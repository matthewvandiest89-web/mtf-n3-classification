"""Reading (L) of Problem 4 of Li-Li (= Question 5.4 of LPR): Corollary D of the paper.
(1) The 15-vertex 4-chromatic example G15 = F_1(0120)[m] (proof of Corollary D, "Examples"): graph6, MTF,
    degrees, chi = 4, twin quotient F_1(0120), not Andrasfai/Vega, hexagon frames.
(2) For each of the 36 boundary graphs of the census (out/census_normalform.json): the least order n of a blow-up
    with delta = n/3 and a vertex of degree > n/3 (integer LP with 1 <= m <= 60 per vertex, scipy.optimize.milp;
    every minimiser is re-checked exactly).  Used for "Minimality, given Theorem A" in the proof of Corollary D and
    for the remark on strict towers after it.  A "None" line only says that the bounded MILP found no slack; the
    exact no-slack certificates for these graphs are produced by ../problem4/noslack_exact.py.
usage: python3 problem4_lp.py > out/problem4_lp.log"""
from lib import *
from families import *
H, names = F(1, '0120')
print('F_1(0120): graph6', g6_encode(H), 'iso to LsaAR@oK_m?{B[ :', is_iso(H, g6_decode('LsaAR@oK_m?{B[')))
print('   vertices:', names)
print('   adjacency:', {names[v]: sorted(names[u] for u in H[v]) for v in range(len(H))})
# weights (r+1, r, 1 ...) with r = 1: a1 = u1 = 2, c2 = d = 1 ... multiplicities must be >= 1; use the point of the proof
w = {'a1': 2, 'u1': 2, 'a2': 1, 'u2': 1, 'a3': 1, 'u3': 1}
mult = [w.get(nm, 1) for nm in names]
print('   multiplicities', dict(zip(names, mult)))
G = blowup(H, mult); n = len(G)
degs = sorted(len(a) for a in G)
print('G = blow-up: n =', n, 'graph6', g6_encode(G))
print('   triangle-free', triangle_free(G), ' maximal', maximal_tf(G), ' degree sequence', degs, ' delta = n/3:', 3 * degs[0] == n, ' max degree', degs[-1])
print('   3-colourable:', colourable(G, 3) is not None, ' 4-colourable:', colourable(G, 4) is not None)
q, m, _ = twin_quotient(G)
print('   twin quotient iso to F_1(0120):', is_iso(q, H), ' multiplicities', sorted(m))
print('   quotient is Andrasfai?', any(is_iso(q, andrasfai(k)) for k in range(1, 7)), ' Vega?', any(is_iso(q, vega(i, mu, nu)) for i in (2, 3) for mu in (0, 1) for nu in (0, 1)))
hf = hexagon_frames(q); print('   hexagon frames of the quotient (violations of D_2):', len(hf))
# direct D_2 violation in G: six vertices such that no vertex is adjacent to more than two of them
hfG = hexagon_frames(G); print('   induced hexagons of G seen at most (in fact exactly) twice by every vertex:', len(hfG), 'e.g.', hfG[0])
print()
# smaller 4-chromatic examples?  for each 4-chromatic boundary graph with a slack vertex, the least n of an integer point with slack
import json
rows = json.load(open('out/census_normalform.json'))
from scipy.optimize import milp, LinearConstraint, Bounds
import numpy as np
print('least order n of a blow-up with delta = n/3 and a vertex of degree > n/3 (exact check of the minimiser):')
for r in rows:
    if r['verdict'] != 'boundary': continue
    Hh = g6_decode(r['g6']); k = len(Hh)
    A = np.zeros((k, k))
    for v in range(k):
        for u in Hh[v]: A[v, u] = 1
    M = 3 * A - 1
    best = None
    for v in range(k):
        lo = np.zeros(k); lo[v] = 1
        res = milp(np.ones(k), constraints=LinearConstraint(M, lo, np.inf), integrality=np.ones(k), bounds=Bounds(1, 60))
        if res.status == 0:
            mm = [int(round(x)) for x in res.x]
            Mw = M_times(Hh, mm)
            assert all(a >= 1 for a in mm) and all(t >= 0 for t in Mw) and Mw[v] > 0
            if best is None or sum(mm) < best[0]: best = (sum(mm), mm)
    print('   %-26s chi=%d %-22s' % (r['g6'], r['chi'], r['labels']), 'min n =', best[0] if best else None, best[1] if best else '(no integer point with slack found; exact certificate: ../problem4/noslack_exact.out)')
