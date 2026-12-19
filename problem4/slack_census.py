"""For each strict tower of the census that is NOT induced in a Vega graph: least n of a blow-up H[m] (m >= 1)
with delta >= n/3 and a vertex of degree > n/3 (exhaustive over m with sum m = n, from n = |H| up to 21 for
|H| <= 15 and up to 18 for |H| >= 16).  Used for Theorem E(2), argument (ii), of the paper.
usage: python3 slack_census.py > slack_census.out"""
import json
from itertools import combinations_with_replacement as cwr
from common import *
from vemb import vega_embeddings

def least_slack(H, nmax):
    k = len(H); nb = [[u for u in range(k) if H[v] >> u & 1] for v in range(k)]
    for n in range(k, nmax + 1):
        if n % 3: continue
        for extra in cwr(range(k), n - k):
            m = [1] * k
            for e in extra: m[e] += 1
            d = [sum(m[u] for u in nb[v]) for v in range(k)]
            if 3 * min(d) >= n and 3 * max(d) > n: return n, m
    return None

cen = json.load(open('../computations/out/census_normalform.json'))
for e in cen:
    if not any(l.startswith('T:') for l in e['labels']): continue
    H = g6_decode(e['g6'])
    if vega_embeddings(H): continue
    r = least_slack(H, 21 if len(H) <= 15 else 18)
    if r:
        G, _ = blowup(H, r[1]); assert maximal_tf(G)
        Q, sz = twin_quotient(G); assert is_iso(Q, H) is not None
        degs = sorted(deg(G, v) for v in range(len(G)))
        print('%-24s |H|=%2d  least slack n = %d, m = %s, degrees %s' % (e['g6'], len(H), r[0], r[1], {d: degs.count(d) for d in set(degs)}), flush=True)
    else:
        print('%-24s |H|=%2d  no slack blow-up with n <= %d' % (e['g6'], len(H), 21 if len(H) <= 15 else 18), flush=True)
