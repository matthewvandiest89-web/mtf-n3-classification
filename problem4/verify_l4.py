"""Least n of a blow-up of L4 with delta >= n/3 and a vertex of degree > n/3 (own exhaustive check, n <= 27):
it is 27 (proof of Theorem E(2) of the paper, chi = 4 part).
usage: python3 verify_l4.py > verify_l4.out"""
from itertools import combinations_with_replacement as cwr
from common import *
from common import g6_decode
for name, s in [('L4', 'NsaCA@c\\boFwEwAK?xG')]:
    H = g6_decode(s); k = len(H); nb = [[u for u in range(k) if H[v] >> u & 1] for v in range(k)]
    for n in range(k, 28):
        if n % 3: continue
        hit = None
        for extra in cwr(range(k), n - k):
            m = [1] * k
            for e in extra: m[e] += 1
            d = [sum(m[u] for u in nb[v]) for v in range(k)]
            if 3 * min(d) >= n and 3 * max(d) > n: hit = m; break
        print(name, 'n =', n, 'slack blow-up:', hit, flush=True)
        if hit: break
