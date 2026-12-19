"""Classes (S), (F), (X) of Theorem A under (E-max): which of these graphs embed in a Vega graph?
(1) cross-check of vemb.py (Proposition 9.6) against brute-force search in Upsilon_i^{00}
    (common.induced_embeddings, 2 <= i <= n+1, complete by Corollary 9.8) on 60 random induced subgraphs of
    Vega graphs and on the 15 normal-form census graphs with <= 13 vertices;
(2) L1-L6, X16, Y14: none embeds (exact, Proposition 9.6; Proposition 9.11 for L2, L4);
(3) F_r(0120), F_r(01201) for r <= 8 embed (found by the search; cf. Proposition 9.13).
usage: python3 check_sporadic.py > check_sporadic.out"""
import sys, time, random, json
from common import *
from vemb import vega_embeddings, realise, in_some_vega
sys.path.insert(0, '../computations')
from families import F as Ffam   # only to build F_r (adjacency as lists of sets) -- converted below

def to_bits(adjsets):
    out = [0] * len(adjsets)
    for v, s in enumerate(adjsets):
        for u in s: out[v] |= 1 << u
    return out

# (1) cross-check on random induced subgraphs of Vega graphs (positive) and on census graphs (both ways)
random.seed(7)
for trial in range(60):
    i = random.randint(2, 6); V, lab = vega(i, 0, 0)
    S = random.sample(range(len(V)), random.randint(4, min(13, len(V))))
    Fh = induced(V, S)
    assert in_some_vega(Fh) is not None
cen = json.load(open('../computations/out/census_normalform.json'))
nb = 0
for e in cen:
    Hh = g6_decode(e['g6'])
    if len(Hh) > 13: continue
    a = in_some_vega(Hh) is not None
    b = any(induced_embeddings(Hh, vega(i, 0, 0)[0]) for i in range(2, len(Hh) + 2))
    assert a == b, e['g6']; nb += 1
print('(1) vemb agrees with brute force on 60 random positives and on %d census graphs (n <= 13, brute force over 2 <= i <= n+1)' % nb)

# (2) sporadic graphs
SP = {'L1': 'Ks`IB?sL_u@[', 'L2': 'MsaAR@g[@cA{BU@{?', 'L3': 'MsaC?`?]BID{Ei@{?', 'L4': 'NsaCA@c\\boFwEwAK?xG',
      'L5': 'OsaCA`a]BsN_JoFG?n?Ei', 'L6': 'OsaCAHcWB_FGEWE{@^?K{', 'X16': 'OsaCB@G[BoBwLGDw@YONo',
      'Y14': 'M?CaC?rTRQQpicrG?'}
for nm, s in SP.items():
    Hh = g6_decode(s); t = time.time()
    r = in_some_vega(Hh)
    msg = 'NO' if r is None else 'YES in Upsilon_%d^{00}' % r[0]
    print('(2) %-4s %2d vertices, 3-col %-5s: induced in a Vega graph: %s  (%.1fs)' % (
        nm, len(Hh), colourable(Hh, 3) is not None, msg, time.time() - t), flush=True)

# (3) families
for word in ('0120', '01201'):
    for r in range(1, 9):
        adj, names = Ffam(r, word)
        Hh = to_bits(adj); t = time.time()
        res = in_some_vega(Hh)
        print('(3) F_%d(%s): %d vertices, induced in a Vega graph: %s  (%.1fs)' % (
            r, word, len(Hh), 'NO' if res is None else 'YES (Upsilon_%d^{00})' % res[0], time.time() - t), flush=True)
