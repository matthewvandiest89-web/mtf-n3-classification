"""Random strict towers with 9..KMAX lights (beyond the census): test Theorem 9.12 of the paper,
(a) <=> (b) <=> (c) <=> (d) <=> (e) (letters as in towers_gen.py), on 400 random strict towers.
Random 3-coloured light graph, made p-maximal by adding random cross-class edges while triangle-free, twins (same p)
removed; strictness by LP (towers_gen.lp_admissible).
usage: python3 towers_random.py [KMAX [SEED]]      (towers_random.out: defaults KMAX = 14, SEED = 1)"""
import sys, random
from common import *
from vemb import vega_embeddings, _acyclic_order
from check_K import K
from towers_gen import tower_graph, lp_admissible
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 14
Q3 = from_edges(8, [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < u ^ (1 << b)])
KG = K(1); cnt = [0, 0, 0]; tries = 0
while cnt[0] < 400 and tries < 200000:
    tries += 1
    k = random.randint(9, KMAX)
    p = [random.randrange(3) for _ in range(k)]
    if len(set(p)) < 3: continue
    L = [0] * k
    pairs = [(u, v) for u in range(k) for v in range(u + 1, k) if p[u] != p[v]]
    random.shuffle(pairs)
    dens = random.random()
    for u, v in pairs:                      # random edges, keep triangle-free
        if random.random() < dens and not (L[u] & L[v]): L[u] |= 1 << v; L[v] |= 1 << u
    for u, v in pairs:                      # saturate (T3)
        if not (L[u] >> v & 1) and not (L[u] & L[v]): L[u] |= 1 << v; L[v] |= 1 << u
    keep = []; seen = set()                 # (T4): drop same-p twins
    for u in range(k):
        if (p[u], L[u]) in seen: continue
        seen.add((p[u], L[u])); keep.append(u)
    if len(keep) < k: continue
    if not lp_admissible(k, L, p): continue
    H = tower_graph(k, L, p)
    assert maximal_tf(H) and len(twin_quotient(H)[0]) == len(H)
    a = bool(vega_embeddings(H)); e = bool(vega_embeddings(H, restrict_outer=list('avcubw')))
    b = not induced_embeddings(Q3, H); c = not induced_embeddings(KG, H)
    col = {6 + m: p[m] for m in range(k)}
    d = _acyclic_order(H, list(col), col) is not None or _acyclic_order(H, list(col), {v: (-x) % 3 for v, x in col.items()}) is not None
    assert a == b == c == d == e, (k, L, p)
    cnt[0] += 1; cnt[1] += a; cnt[2] += not a
print('random strict towers with 9..%d lights (n = 15..%d): %d tested, %d embeddable, %d not; Theorem 9.12 (a)-(e) held in all'
      % (KMAX, KMAX + 6, cnt[0], cnt[1], cnt[2]))
