"""Do F_1(01201), F_2(0120), F_2(01201) embed in Vega graphs?  (Explicit embeddings, smallest i; cf. Proposition 9.13.)
usage: python3 verify_f2.py > verify_f2.out"""
import time
from common import *
for name, s in [('F_1(01201)', 'MsaABHoN_aBWBi@J?'), ('F_2(0120)', 'OsaCAH_[BoFGEwA{?^?Lw'), ('F_2(01201)', 'PsaCA@c[BwFwCGEw@yOGe?}?')]:
    F = g6_decode(s)
    for i in range(2, len(F) + 1):
        t = time.time(); V, lab = vega(i, 0, 0); e = induced_embeddings(F, V)
        if e:
            assert check_induced(F, V, e[0])
            print(name, len(F), 'vertices: induced in Upsilon_%d^{00}; missing' % i, [lab[x] for x in range(len(V)) if x not in e[0]], flush=True)
            break
    else:
        print(name, 'not induced in Upsilon_i^{00} for i <=', len(F), flush=True)
