"""Theorem 9.12 of the paper, tested on the 25 strict towers of the census (n <= 17;
../computations/out/census_normalform.json).  For each tower H we compute, exactly:
  (a) H embeds (is an induced subgraph of some Vega graph)          vemb.vega_embeddings
  (b) H contains no induced Q3                                       common.induced_embeddings
  (c) H contains no induced K = Cay(Z_12, {+-2, +-3})                common.induced_embeddings
  (d) for every strict frame the tower datum (L, p) is ordered, i.e. has no rotating hexagon (Lemma 4.1)
  (e) H is an induced subgraph of Upsilon_j^{00} - {x, y}            vemb with outer labels restricted to avcubw
and assert (a) <=> (b) <=> (c) <=> (d) <=> (e).
usage: python3 towers_census.py > towers_census.out
A strict frame h0..h5 of H gives the light graph L = H - Q with p(m) = k iff N(m) cap Q = {h_k, h_{k+3}}.
(L, p) is ORDERED if the digraph  s -> t  (p(t) = p(s)+1, s~t)  /  t -> s  (p(t) = p(s)+1, s !~ t)  is acyclic
(for one of the two cyclic orientations of Z_3; reversing the hexagon swaps them)."""
import json
from common import *
from vemb import vega_embeddings, in_some_vega
from check_K import K

Q3 = from_edges(8, [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < u ^ (1 << b)])

def induced_c6(H):
    n = len(H); res = []
    nb = [[u for u in range(n) if H[v] >> u & 1] for v in range(n)]
    def ext(path):
        if len(path) == 6:
            if H[path[5]] >> path[0] & 1: res.append(tuple(path))
            return
        for u in nb[path[-1]]:
            if u in path or u < path[0]: continue
            if len(path) == 5:
                ok = (H[u] >> path[0] & 1) and all(not (H[u] >> path[j] & 1) for j in range(1, 4))
            else:
                ok = all(not (H[u] >> path[j] & 1) for j in range(len(path) - 1))
            if ok: ext(path + [u])
    for s in range(n): ext([s])
    # remove nonedge to path[0] check for last vertex: handled since u must be adjacent to path[0] only at closure
    out = []
    for c in res:
        # induced: only consecutive adjacencies
        if all((H[c[a]] >> c[b] & 1) == (1 if (b - a) % 6 in (1, 5) else 0) for a in range(6) for b in range(6) if a != b):
            out.append(c)
    return out

def strict_frames(H):
    n = len(H); fr = []
    for c in induced_c6(H):
        qmask = sum(1 << x for x in c); ok = True
        for y in range(n):
            if y in c: continue
            nbq = [j for j in range(6) if H[y] >> c[j] & 1]
            if len(nbq) != 2 or nbq[1] - nbq[0] != 3: ok = False; break
        if ok: fr.append(c)
    return fr

def lights(H, c):
    L = [y for y in range(len(H)) if y not in c]
    p = {}
    for y in L:
        p[y] = min(j for j in range(6) if H[y] >> c[j] & 1)
    return L, p

def ordered(H, L, p, sign=1):
    col = {y: (sign * p[y]) % 3 for y in L}
    from vemb import _acyclic_order
    return _acyclic_order(H, L, col) is not None

if __name__ == '__main__':
    cen = json.load(open('../computations/out/census_normalform.json'))
    for e in cen:
        if not any(l.startswith('T:') for l in e['labels']): continue
        H = g6_decode(e['g6'])
        fr = strict_frames(H)
        ords = []
        for c in fr:
            L, p = lights(H, c)
            ords.append(ordered(H, L, p, 1) or ordered(H, L, p, -1))
        cert = vega_embeddings(H)
        noxy = vega_embeddings(H, restrict_outer=['a', 'v', 'c', 'u', 'b', 'w'])
        hasK = bool(induced_embeddings(K(1), H))
        hasQ3 = bool(induced_embeddings(Q3, H))
        print('%-24s n=%2d frames=%d ordered-frames=%d  Vega=%s  Vega-without-x,y=%s  contains-Q3=%s  contains-K=%s' % (
            e['g6'], len(H), len(fr) // 2, sum(ords) // 2, bool(cert), bool(noxy), hasQ3, hasK))
        assert bool(cert) == bool(noxy) == (sum(ords) == len(ords)) == (sum(ords) > 0) == (not hasK) == (not hasQ3)
    print('Theorem 9.12: (a) <=> (b) <=> (c) <=> (d) <=> (e) on all 25 census towers')
