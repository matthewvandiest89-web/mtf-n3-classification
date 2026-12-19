"""Reading (E), second search for Theorem E(3) of the paper (uses Theorem A).
Counterexamples: triangle-free, NOT maximal G with delta >= n/3 and a vertex of degree > n/3, whose twin quotient is not an
induced subgraph of any Vega graph.  Exhaustive for n <= NMAX:
  every triangle-free G is a spanning subgraph of a maximal triangle-free G' on the same vertex set (add edges
  greedily), and delta(G') >= delta(G) >= n/3; by Theorem A, G' = H[m] with H in normal form, |H| <= n, i.e. H is
  in the census list (complete for |H| <= 17).  So we enumerate all such G' (all H, all m with sum n and
  delta >= n/3) and all edge sets D with delta(G' - D) >= n/3, D non-empty.
The first, Theorem-A-free search is enum_tf_small.py.
usage: python3 partB_search.py [NMAX]       (partB_search.out: NMAX = 11, about 40 s)"""
import sys, json
from itertools import combinations_with_replacement as cwr
from common import *
from vemb import vega_embeddings

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 11
cen = [g6_decode(e['g6']) for e in json.load(open('../computations/out/census_normalform.json'))]
cache = {}
def embeddable(Q):
    key = tuple(sorted(deg(Q, v) for v in range(len(Q)))), len(Q)
    for (Qc, ans) in cache.get(key, []):
        if is_iso(Qc, Q) is not None: return ans
    ans = bool(vega_embeddings(Q))
    cache.setdefault(key, []).append((Q, ans))
    return ans

for n in range(3, NMAX + 1):
    need = -(-n // 3)          # ceil(n/3)
    nG = nD = 0; hits = []
    for H in cen:
        k = len(H)
        if k > n: continue
        nb = [[u for u in range(k) if H[v] >> u & 1] for v in range(k)]
        for extra in cwr(range(k), n - k):
            m = [1] * k
            for e in extra: m[e] += 1
            d = [sum(m[u] for u in nb[v]) for v in range(k)]
            if min(d) < need: continue
            G0, _ = blowup(H, m); nG += 1
            E = [(u, v) for u in range(n) for v in range(u) if G0[u] >> v & 1]
            budget = [deg(G0, v) - need for v in range(n)]
            E = [(u, v) for (u, v) in E if budget[u] > 0 and budget[v] > 0]
            G = list(G0)
            def rec(j, any_del):
                global nD
                if j == len(E):
                    if not any_del: return
                    nD += 1
                    degs = [deg(G, v) for v in range(n)]
                    if 3 * max(degs) <= n: return
                    Q, sz = twin_quotient(G)
                    if not embeddable(Q):
                        hits.append((list(G), len(Q), sorted(degs)))
                    return
                rec(j + 1, any_del)
                u, v = E[j]
                if budget[u] > 0 and budget[v] > 0:
                    budget[u] -= 1; budget[v] -= 1; G[u] &= ~(1 << v); G[v] &= ~(1 << u)
                    rec(j + 1, True)
                    budget[u] += 1; budget[v] += 1; G[u] |= 1 << v; G[v] |= 1 << u
            rec(0, False)
    # report distinct hits up to isomorphism
    reps = []
    for G, q, dg in hits:
        if not any(len(R) == len(G) and is_iso(R, G) is not None for R, _, _ in reps):
            reps.append((G, q, dg))
    print('n=%2d: MTF supergraphs G\' = %d, proper spanning subgraphs with delta >= n/3 = %d, counterexamples (up to iso) = %d'
          % (n, nG, nD, len(reps)), flush=True)
    for G, q, dg in reps[:20]:
        assert triangle_free(G) and not maximal_tf(G)
        print('    quotient order %d, degrees %s, edges %s' % (q, {x: dg.count(x) for x in set(dg)},
              [(u, v) for u in range(n) for v in range(u) if G[u] >> v & 1]))
