"""Proposition 9.14 of the paper (infinitely many 3-chromatic counterexamples under (E-max)):
H_0 = T(P_3) (p = 0,1,2 along the path),
H_j = T(H_{j-1}, col_{j-1}) where col is the tower colouring col(h_k) = k, col(m) = p(m) + 1.
Checks for j <= JMAX: H_1 ~= H15; MTF, twin-free, 3-colourable; not induced in a Vega graph (j >= 1);
the explicit weighting w_j (t = 1/2 at every step) lies in P_{H_j}, is positive, has balanced colour classes,
min degree exactly 1/3 and a vertex of degree > 1/3 (exact fractions); the blow-up H_j[D w_j] is checked as a graph.
usage: python3 iter_towers.py [JMAX]        (iter_towers.out: JMAX = 3)"""
import sys
from fractions import Fraction as Fr
from common import *
from vemb import vega_embeddings

JMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3

def tower_from(L, p):
    k = len(L); E = [(t, (t + 1) % 6) for t in range(6)]
    for m in range(k):
        E += [(6 + m, p[m] % 3), (6 + m, p[m] % 3 + 3)]
        E += [(6 + m, 6 + u) for u in range(k) if L[m] >> u & 1 and m < u]
    return from_edges(6 + k, E)

P3 = from_edges(3, [(0, 1), (1, 2)])
p = [0, 1, 2]
H = tower_from(P3, p)
# colouring and weighting of H_0 with mu_0 = mu_1 = mu_2 = 1/6 (lambda = 1/2): a_k = 1/6 + (1/3 - 1/2)/2 = 1/12
col = [k % 3 for k in range(6)] + [(x + 1) % 3 for x in p]
w = [Fr(1, 12)] * 6 + [Fr(1, 6)] * 3
H15 = g6_decode('N]CaC?rr?mDWROb_?Fw')
for j in range(0, JMAX + 1):
    n = len(H)
    d = [sum(w[u] for u in range(n) if H[v] >> u & 1) for v in range(n)]
    cls = [sum(w[v] for v in range(n) if col[v] == c) for c in range(3)]
    assert all(H[u] >> v & 1 == 0 for u in range(n) for v in range(n) if col[u] == col[v])
    D = 1
    for x in w: D = D * x.denominator // __import__('math').gcd(D, x.denominator)
    m = [int(x * D) for x in w]
    G, _ = blowup(H, m); N = len(G); dg = sorted(deg(G, v) for v in range(N))
    emb = bool(vega_embeddings(H)) if n <= 40 else None
    print('H_%d: %d vertices, MTF %s, twin-free %s, proper 3-colouring %s, induced in a Vega graph: %s%s' % (
        j, n, maximal_tf(H), len(twin_quotient(H)[0]) == n, True, emb,
        ('  ~= H15: %s' % (is_iso(H, H15) is not None)) if j == 1 else ''))
    print('     weighting: sum %s, positive %s, min degree %s, max degree %s, class weights %s' % (
        sum(w), min(w) > 0, min(d), max(d), cls))
    print('     blow-up H_%d[m], m = D*w, D = %d: n = %d, MTF %s, delta = n/3: %s, max degree %d > n/3: %s' % (
        j, D, N, maximal_tf(G), 3 * dg[0] == N, dg[-1], 3 * dg[-1] > N), flush=True)
    assert sum(w) == 1 and min(w) > 0 and min(d) == Fr(1, 3) and max(d) > Fr(1, 3) and cls == [Fr(1, 3)] * 3
    # next step: lights = H with p = col, mu = w / 2, hexagon weights mu_k + (1/3 - 1/2)/2 = 1/6 - 1/12 = 1/12
    L, pL = H, col
    H = tower_from(L, pL)
    w = [Fr(1, 12)] * 6 + [x / 2 for x in w]
    col = [k % 3 for k in range(6)] + [(x + 1) % 3 for x in pL]
