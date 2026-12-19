"""The obstruction K_s (s = +1, -1): two hexagons h_0..h_5 and q_0..q_5, q_j ~ h_{s j mod 3}, h_{s j mod 3 + 3}.
Both are isomorphic to K = Cay(Z_12, {+-2, +-3}).  Claim (Corollary 9.10 of the paper, there proved by hand):
K_+ and K_- are not induced subgraphs of any Vega graph (exact, two independent searches).
usage: python3 check_K.py > check_K.out"""
import time
from common import *
from vemb import vega_embeddings, in_some_vega

def K(s):
    E = [(j, (j + 1) % 6) for j in range(6)] + [(6 + j, 6 + (j + 1) % 6) for j in range(6)]
    for j in range(6):
        k = (s * j) % 3
        E += [(6 + j, k), (6 + j, k + 3)]
    return from_edges(12, E)

if __name__ == '__main__':
    Kp, Km = K(1), K(-1)
    for nm, G in (('K_+', Kp), ('K_-', Km)):
        degs = sorted(deg(G, v) for v in range(12))
        print(nm, 'degrees', degs, 'triangle-free', triangle_free(G), 'MTF', maximal_tf(G),
              'twin-free', len(twin_quotient(G)[0]) == 12, '3-col', colourable(G, 3) is not None)
    print('K_+ ~= K_- :', is_iso(Kp, Km) is not None)
    print('K_+ ~= census tower K@HIbAJdTKZ? :', is_iso(Kp, g6_decode('K@HIbAJdTKZ?')) is not None,
          '  K_- ~= it:', is_iso(Km, g6_decode('K@HIbAJdTKZ?')) is not None)
    for nm, G in (('K_+', Kp), ('K_-', Km)):
        t = time.time()
        print(nm, 'structural search (vemb): induced in some Vega graph:', bool(vega_embeddings(G)), '%.1fs' % (time.time() - t))
        # brute force: K is 3-colourable, so s <= |K| = 12 inner vertices and i <= 13 suffices (Corollary 9.8)
        for i in range(2, 14):
            t = time.time(); V, lab = vega(i, 0, 0)
            e = induced_embeddings(G, V)
            print('   brute force: %s induced in Upsilon_%d^{00}: %s  (%.1fs)' % (nm, i, bool(e), time.time() - t), flush=True)
