"""Independent brute-force check (common.induced_embeddings, no structure used except the index reduction,
Lemma 9.7 / Corollary 9.8 of the paper): H is not induced in Upsilon_i^{00} for 2 <= i <= IMAX, where
IMAX = s_max + 1 and s_max = |H| - 1 if H is not 3-colourable (then not all vertices can be inner), else |H|.
NAME is one of Q3, L1, L3, L4, L5, L6, X16, T14 (= M??GhTI`Zo|OlGtO?), T15 (= H15).
usage: python3 brute_checks.py NAME > brute_NAME.out"""
import sys, time
from common import *
G6 = {'L1': 'Ks`IB?sL_u@[', 'L3': 'MsaC?`?]BID{Ei@{?', 'L4': 'NsaCA@c\\boFwEwAK?xG',
      'L5': 'OsaCA`a]BsN_JoFG?n?Ei', 'L6': 'OsaCAHcWB_FGEWE{@^?K{', 'X16': 'OsaCB@G[BoBwLGDw@YONo',
      'T15': 'N]CaC?rr?mDWROb_?Fw', 'T14': 'M??GhTI`Zo|OlGtO?'}
nm = sys.argv[1]
if nm == 'Q3':
    H = from_edges(8, [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < u ^ (1 << b)])
else:
    H = g6_decode(G6[nm])
s = len(H) if colourable(H, 3) else len(H) - 1
for i in range(2, s + 2):
    t = time.time(); V, lab = vega(i, 0, 0)
    e = induced_embeddings(H, V)
    print('%s (%d vertices): induced in Upsilon_%d^{00}: %s  (%.1fs)' % (nm, len(H), i, bool(e), time.time() - t), flush=True)
    if e: print('   embedding', [lab[x] for x in e[0]]); break
