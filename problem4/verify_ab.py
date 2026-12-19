"""(a) The 21-vertex blow-up G21 of L2 (proof of Theorem E(2) of the paper): MTF, degrees, chi = 4, twin quotient
    L2, and no blow-up of L2 with n <= 20 has delta >= n/3 and a vertex of degree > n/3.
(b) F_1(0120) is induced in Upsilon_3^{mu nu}; G15 = Upsilon_3^{00}[m] (Section 9.2).
Also: Vega indexing (our definition vs. Li-Li's verbal definition), Upsilon_1 in Upsilon_2, and
T(P_3) = Upsilon_2 - {3, v, w, y}, F_1(0120) = Upsilon_3 - {0, 5, y} (Section 9.2).
usage: python3 verify_ab.py > verify_ab.out"""
from itertools import combinations_with_replacement as cwr
from fractions import Fraction
from common import *

L2 = g6_decode('MsaAR@g[@cA{BU@{?')          # paper, Table (graph6 of L_2)
k = len(L2)
print('L2: %d vertices, MTF %s, twin-free %s, 3-col %s, 4-col %s' % (
    k, maximal_tf(L2), len(twin_quotient(L2)[0]) == k, colourable(L2, 3) is not None, colourable(L2, 4) is not None))

# (a) own search for the least n with an L2 blow-up having delta >= n/3 and a vertex of degree > n/3
best = None
for n in range(k, 22):
    if best: break
    for extra in cwr(range(k), n - k):
        m = [1] * k
        for e in extra: m[e] += 1
        d = [sum(m[u] for u in range(k) if L2[v] >> u & 1) for v in range(k)]
        if 3 * min(d) >= n and 3 * max(d) > n:
            best = (n, m); break
    print('  n=%d: slack blow-up exists: %s' % (n, best is not None and best[0] == n))
n, m_found = best
m = [2,1,2,1,1,2,2,1,1,1,2,2,2,1]           # the weighting G21 of the paper (proof of Theorem E(2))
G, idx = blowup(L2, m)
N = len(G); degs = sorted(deg(G, v) for v in range(N))
print('(a) G = L2[m], m =', m, '(own search first finds', m_found, ')')
print('   n =', N, ' degrees:', {d: degs.count(d) for d in set(degs)})
print('   triangle-free', triangle_free(G), ' maximal triangle-free', maximal_tf(G))
print('   delta >= n/3:', 3 * degs[0] >= N, ' delta = n/3:', 3 * degs[0] == N, ' vertex of degree > n/3:', 3 * degs[-1] > N)
c3 = colourable(G, 3); c4 = colourable(G, 4)
print('   3-colourable:', c3 is not None, ' 4-colouring found:', c4 is not None)
if c4: assert all(c4[u] != c4[v] for u in range(N) for v in range(N) if G[u] >> v & 1)
Q, sizes = twin_quotient(G)
print('   twin quotient has', len(Q), 'vertices, sizes', sorted(sizes), ' iso to L2:', is_iso(Q, L2) is not None)

# Vega indexing: our construction vs Li-Li's literal one (same labelled edge set?)
for i in range(2, 9):
    for mu in (0, 1):
        for nu in (0, 1):
            A, la = vega(i, mu, nu); B, lb = vega_li_li(i, mu, nu)
            assert edgeset(A, la) == edgeset(B, lb), (i, mu, nu)
            assert len(A) == 3 * i + 7 - mu - nu and maximal_tf(A) and len(twin_quotient(A)[0]) == len(A)
print('Vega: our hexagon a v c u b w and Li-Li\'s cycle a w b u c v a give identical labelled graphs, i=2..8, all mu,nu;'
      ' all are MTF, twin-free, of order 3i+7-mu-nu')

# (b) F_1(0120) = twin quotient of G15, embedded in Upsilon_3^{mu nu}
G15 = g6_decode('N?Kuf?MwMWCPCTCXX_W')
F1, s15 = twin_quotient(G15)
print('(b) G15: n=%d, MTF %s; quotient has %d vertices, iso to paper\'s F_1(0120) graph6 LsaAR@oK_m?{B[: %s' % (
    len(G15), maximal_tf(G15), len(F1), is_iso(F1, g6_decode('LsaAR@oK_m?{B[')) is not None))
for mu in (0, 1):
    for nu in (0, 1):
        V, lab = vega(3, mu, nu)
        e = induced_embeddings(F1, V)
        if e:
            phi = e[0]; assert check_induced(F1, V, phi)
            print('   Upsilon_3^{%d%d}: induced embedding (quotient vertex -> Vega label):' % (mu, nu),
                  {q: lab[phi[q]] for q in range(len(F1))}, ' missing:', [lab[x] for x in range(len(V)) if x not in phi])
        else:
            print('   Upsilon_3^{%d%d}: none' % (mu, nu))
# G15 explicitly as a blow-up of Upsilon_3^{00} with empty classes: class sizes on Vega vertices
V, lab = vega(3, 0, 0); phi = induced_embeddings(F1, V)[0]
mv = {lab[x]: 0 for x in range(len(V))}
for q in range(len(F1)): mv[lab[phi[q]]] = s15[q]
Hm = [mv[lab[x]] for x in range(len(V))]
Gb, _ = blowup(V, Hm)
print('   Upsilon_3^{00}[m] with m =', mv, ' is isomorphic to G15:', is_iso(Gb, G15) is not None)
for i in (2, 3):
    print('   F_1(0120) in Upsilon_2^{mu nu}?', [bool(induced_embeddings(F1, vega(2, a, b)[0])) for a in (0, 1) for b in (0, 1)]) if i == 2 else None
TP3 = g6_decode('H?q`qjo')
print('T(P_3) (9 vertices, MTF %s) induced in Upsilon_2^{00,01,10,11}:' % maximal_tf(TP3),
      [bool(induced_embeddings(TP3, vega(2, a, b)[0])) for a in (0, 1) for b in (0, 1)])
# Upsilon_1 (Li-Li give no range for i): Upsilon_1^{00} is induced in Upsilon_2^{00}
V1, _ = vega(1, 0, 0)
print('Upsilon_1^{00}: %d vertices, triangle-free %s, MTF %s; induced in Upsilon_2^{00}: %s' % (
    len(V1), triangle_free(V1), maximal_tf(V1), bool(induced_embeddings(V1, vega(2, 0, 0)[0]))))
# explicit statements used in the paper
V, lab = vega(2, 0, 0)
print('T(P_3) ~= Upsilon_2^{00} - {3, v, w, y}:', is_iso(induced(V, [p for p in range(len(V)) if lab[p] not in (3, 'v', 'w', 'y')]), TP3) is not None)
V, lab = vega(3, 0, 0)
print('F_1(0120) ~= Upsilon_3^{00} - {0, 5, y}:', is_iso(induced(V, [p for p in range(len(V)) if lab[p] not in (0, 5, 'y')]), F1) is not None)
C52, _ = blowup(from_edges(5, [(j, (j + 1) % 5) for j in range(5)]), [2] * 5)
print('C_5[2]: n=10, MTF %s, degrees %s' % (maximal_tf(C52), sorted({deg(C52, v) for v in range(10)})))
P = g6_decode('HKLTE?N')   # paper, Sec. 3: T(P_3,p)
print('H?q`qjo ~= HKLTE?N (paper\'s T(P_3,p)):', is_iso(TP3, P) is not None, ' degrees', sorted(deg(TP3, v) for v in range(9)))
