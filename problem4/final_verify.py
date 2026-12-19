"""Checks of explicit statements of Section 9 of the paper.
(1) Proposition 9.13: the explicit embedding of F_r(0120), F_r(01201) into a Vega graph, r = 1..12.
(2) H15 = Cay(Z_12, {+-2, +-3}) + s_0, s_1, s_2 (Section 9.4, Corollary 9.10, Theorem E(2)): graph6, MTF,
    twin-free, degrees, 3-colourable, does not embed, contains K.
(3) The cube Q_3 and the crown graphs (Theorem E(3)); orders of blow-ups of Q_3 with slack.
usage: python3 final_verify.py > final_verify.out"""
import sys
from common import *
from vemb import vega_embeddings, realise
from check_K import K
sys.path.insert(0, '../computations')
from families import F as Ffam

def to_bits(adjsets):
    out = [0] * len(adjsets)
    for v, s in enumerate(adjsets):
        for u in s: out[v] |= 1 << u
    return out

# (1) outer: a1->a, u1->b, d->c, a2->u, u2->v, c2->w, c1->x, (d2->y);
#     inner order: a3^G, z_0^B, (x_l^R, v_l^G, z_l^B) for l = 1..r, u3^R
for word in ('0120', '01201'):
    for r in range(1, 13):
        adj, names = Ffam(r, word); H = to_bits(adj); ix = {nm: t for t, nm in enumerate(names)}
        c1, d, c2 = 'z1_g0_l0', 'z2_g1_l0', 'z1_g3_l0'
        phi = {ix['a1']: 'a', ix['u1']: 'b', ix[d]: 'c', ix['a2']: 'u', ix['u2']: 'v', ix[c2]: 'w', ix[c1]: 'x'}
        if word == '01201': phi[ix['z2_g4_l0']] = 'y'
        order = [ix['a3'], ix['z3_g2_l0']]
        col = {ix['a3']: 1, ix['z3_g2_l0']: 2, ix['u3']: 0}
        for l in range(1, r + 1):
            xs, vs, zs = ix['x3_%d' % l], ix['v3_%d' % l], ix['z3_g2_l%d' % l]
            order += [xs, vs, zs]; col[xs] = 0; col[vs] = 1; col[zs] = 2
        order.append(ix['u3'])
        assert len(phi) + len(order) == len(H)
        i, emb, V, lab = realise(H, (phi, col, order))        # asserts that the map is an induced embedding
        # smallest i: search Upsilon_j for j from 2 up with the structural certificate (any)
        print('(1) F_%d(%s): explicit map is an induced embedding into Upsilon_%d^{00}%s' % (
            r, word, i, ' (uses no y, so also into Upsilon_%d^{10})' % i if word == '0120' else ''))

# (2) H15
E = [(a, b) for a in range(12) for b in range(a + 1, 12) if (b - a) % 12 in (2, 3, 9, 10)]
for t in range(3):
    E += [(12 + t, j) for j in range(12) if (j // 2) % 3 == t]
E += [(14, 12), (14, 13)]
H15 = from_edges(15, E)
g = g6_decode('N]CaC?rr?mDWROb_?Fw')
degs = sorted(deg(H15, v) for v in range(15))
print('(2) H15: iso to census tower N]CaC?rr?mDWROb_?Fw:', is_iso(H15, g) is not None,
      '| MTF', maximal_tf(H15), '| twin-free', len(twin_quotient(H15)[0]) == 15,
      '| degrees', {x: degs.count(x) for x in set(degs)}, '| 3-colourable', colourable(H15, 3) is not None,
      '| induced in a Vega graph:', bool(vega_embeddings(H15)), '| contains K:', bool(induced_embeddings(K(1), H15)))

# (3) cube and crown graphs
Q3 = from_edges(8, [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < u ^ (1 << b)])
print('(3) Q3: triangle-free', triangle_free(Q3), 'MTF', maximal_tf(Q3), 'twin-free', len(twin_quotient(Q3)[0]) == 8,
      '3-regular on 8 vertices (3 > 8/3); induced in a Vega graph:', bool(vega_embeddings(Q3)))
for t in range(3, 9):
    S = from_edges(2 * t, [(a, t + b) for a in range(t) for b in range(t) if a != b])
    print('    crown S_%d (K_{%d,%d} minus a perfect matching, %d-regular, n = %d, slack %s): induced in a Vega graph: %s' % (
        t, t, t, t - 1, 2 * t, 3 * (t - 1) > 2 * t, bool(vega_embeddings(S))))
# blow-ups of Q3: for which n is there m >= 1 with delta >= n/3 (all of them have slack: Q3[m] is not regular-1/3)
from itertools import combinations_with_replacement as cwr
ok = []
for n in range(8, 41):
    hit = None
    for extra in cwr(range(8), n - 8):
        m = [1] * 8
        for e in extra: m[e] += 1
        d = [sum(m[u] for u in range(8) if Q3[v] >> u & 1) for v in range(8)]
        if 3 * min(d) >= n and 3 * max(d) > n: hit = m; break
    if hit: ok.append(n)
print('    n in [8, 40] with a blow-up Q3[m], delta >= n/3 and a vertex of degree > n/3:', ok)
