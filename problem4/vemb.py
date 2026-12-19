"""Exact decision procedure: is a graph H an induced subgraph of some Vega graph Upsilon_i^{mu nu}?
Implementation of the embedding criterion, Proposition 9.6 of the paper (library module, no output).

Structure used (paper, Lemma 9.4 and Proposition 9.6):
  * Upsilon_i^{mu nu} is an induced subgraph of Upsilon_i^{00}, so only mu = nu = 0 matters.
  * Outer vertices O = a v c u b w x y (hexagon a v c u b w, x~a,b,c, y~u,v,w, x~y) have fixed adjacency.
  * An inner vertex of class R / G / B is adjacent, among the outer vertices, exactly to {a,u} / {b,v} / {c,w}.
  * Inner adjacency: with colours R=0, G=1, B=2 there is a linear order (key) on the inner vertices with
       col(t) = col(s)+1 (mod 3)  ==>  ( s ~ t  <=>  key(s) < key(t) ),  and equal colours non-adjacent.
    Conversely every finite 3-coloured set with such an order is realised by inner vertices of Upsilon_i, i >= k+4.
So H embeds iff V(H) splits into an injective outer part phi: A -> O (induced) and an inner part with a class
colouring compatible with phi and an acyclic "orientation digraph".  The search below is exhaustive over these
choices; every positive answer is turned into an explicit embedding into Upsilon_i^{00} and checked.
"""
from common import *

OUT = ['a', 'v', 'c', 'u', 'b', 'w', 'x', 'y']
_oe = set()
_hexa = ['a', 'v', 'c', 'u', 'b', 'w']
for t in range(6): _oe.add(frozenset((_hexa[t], _hexa[(t + 1) % 6])))
for o in 'abc': _oe.add(frozenset(('x', o)))
for o in 'uvw': _oe.add(frozenset(('y', o)))
_oe.add(frozenset(('x', 'y')))
def out_adj(p, q): return frozenset((p, q)) in _oe
CLASS_NB = {0: {'a', 'u'}, 1: {'b', 'v'}, 2: {'c', 'w'}}   # R, G, B


def _acyclic_order(H, inner, col):
    """inner: list of vertices, col: dict.  Return a linear order (list) with the required property, or None."""
    S = list(inner)
    succ = {s: [] for s in S}; indeg = {s: 0 for s in S}
    for s in S:
        for t in S:
            if s == t: continue
            if col[t] == (col[s] + 1) % 3:
                if H[s] >> t & 1: succ[s].append(t); indeg[t] += 1     # s -> t : s before t
                else: succ[t].append(s); indeg[s] += 1                 # t before s
            elif col[t] == col[s] and (H[s] >> t & 1):
                return None
    order = []; Q = [s for s in S if indeg[s] == 0]
    while Q:
        s = Q.pop(); order.append(s)
        for t in succ[s]:
            indeg[t] -= 1
            if indeg[t] == 0: Q.append(t)
    return order if len(order) == len(S) else None


def vega_embeddings(H, first_only=True, restrict_outer=None):
    """Yield certificates (phi_outer dict, col dict, order list).  Exhaustive."""
    n = len(H)
    outer_labels = OUT if restrict_outer is None else restrict_outer
    order_v = sorted(range(n), key=lambda v: -deg(H, v))
    phi = {}        # vertex -> outer label
    col = {}        # inner vertex -> class
    res = []

    def consistent(v):
        # check v against all previously assigned vertices
        for u in list(phi) + list(col):
            if u == v: continue
            e = H[u] >> v & 1
            if v in phi and u in phi:
                if e != out_adj(phi[u], phi[v]): return False
            elif v in phi or u in phi:
                o = phi[v] if v in phi else phi[u]; s = u if v in phi else v
                want = o in CLASS_NB[col[s]]
                if e != want: return False
            else:
                if col[u] == col[v] and e: return False
        return True

    def rec(k):
        if k == n:
            o = _acyclic_order(H, list(col), col)
            if o is not None:
                res.append((dict(phi), dict(col), o))
                return first_only
            return False
        v = order_v[k]
        used = set(phi.values())
        for lab in outer_labels:
            if lab in used: continue
            phi[v] = lab
            if consistent(v) and rec(k + 1): return True
            del phi[v]
        for c in range(3):
            col[v] = c
            if consistent(v):
                # cheap partial acyclicity check every few steps
                if len(col) % 4 or _acyclic_order(H, list(col), col) is not None:
                    if rec(k + 1): return True
            del col[v]
        return False

    rec(0)
    return res


def realise(H, cert):
    """Turn a certificate into an explicit injective map V(H) -> labels of Upsilon_i^{00}; return (i, phi, V, lab)."""
    phi_o, col, order = cert
    k = len(order)
    i = max(2, k + 4)
    # keys: R vertex r has key r + i - 1/2, G vertex g has key g, B vertex b has key b - i + 1/4.
    # Use 4*key to stay integral: R: 4r+4i-2, G: 4g, B: 4b-4i+1.
    cur = 4 * i + 1      # start inside the common window [i+1/4, 2i-7/4]
    pos = {}
    for s in order:
        c = col[s]
        # least admissible 4*key > cur with the right residue mod 4
        want = {0: 2, 1: 0, 2: 1}[c]
        x = cur + 1
        while x % 4 != want: x += 1
        cur = x
        if c == 0: pos[s] = (x - 4 * i + 2) // 4
        elif c == 1: pos[s] = x // 4
        else: pos[s] = (x + 4 * i - 1) // 4
    V, lab = vega(i, 0, 0)
    li = {l: t for t, l in enumerate(lab)}
    phi = [None] * len(H)
    for v, o in phi_o.items(): phi[v] = li[o]
    for s, p in pos.items():
        assert {0: range(0, i), 1: range(i, 2 * i), 2: range(2 * i, 3 * i - 1)}[col[s]].__contains__(p), (s, p, i)
        phi[s] = li[p]
    assert check_induced(H, V, phi)
    return i, phi, V, lab


def in_some_vega(H):
    c = vega_embeddings(H)
    if not c: return None
    return realise(H, c[0])
