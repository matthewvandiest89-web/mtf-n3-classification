"""Small exact checks quoted in Section 9 of the paper.
(1) 15-vertex blow-ups of L2, L3, F_1(01201) with one doubled vertex, and L4 with m = 1 (proof of Corollary D,
    "Minimality, given Theorem A": no admissible m with sum m = 15);
(2) regular blow-ups: rational null space of 3A - J for L1-L6, X16, F_r(0120), F_r(01201) (r <= 3), with exact
    certificates (Section 9.9 "Regular graphs"; proof of Corollary D: for L2, L4 every solution of (3A - J)w = 0
    vanishes somewhere);
(3) pairwise non-isomorphism of these graphs of equal order.
usage: python3 final_checks.py > out/final_checks.log"""
from fractions import Fraction
import numpy as np, sympy as sp
from scipy.optimize import linprog
from lib import *
from families import *

G = {k.split()[0]: g6_decode(v) for k, v in SPORADIC.items()}
G['X16'] = g6_decode(X16)
for r in (1, 2, 3):
    G['F_%d(0120)' % r] = F(r, '0120')[0] if isinstance(F(r, '0120'), tuple) else F(r, '0120')
    G['F_%d(01201)' % r] = F(r, '01201')[0] if isinstance(F(r, '01201'), tuple) else F(r, '01201')

print('== 15-vertex blow-ups (one doubled vertex) with delta >= n/3')
for nm in ('L2', 'L3', 'F_1(01201)'):
    H = G[nm]; n = len(H); assert n == 14
    ok = [v for v in range(n) if all(x >= 0 for x in M_times(H, [2 if u == v else 1 for u in range(n)]))]
    print(nm, 'admissible doubled vertices:', ok)
H = G['L4']; print('L4 with m=1: min degree', min(len(H[v]) for v in range(15)), 'n/3 =', 5)

print('== regular blow-ups: positive w with (3A-J)w = 0 ?')
for nm, H in G.items():
    n = len(H)
    M = sp.Matrix(n, n, lambda i, j: (3 if j in H[i] else 0) - 1)
    ns = M.nullspace()
    if not ns:
        print(nm, 'nullspace 0: NO regular blow-up'); continue
    B = np.array([[float(v[i]) for v in ns] for i in range(n)])
    k = len(ns)
    # maximise t: B c >= t, sum(Bc)=1
    res = linprog([0]*k + [-1], A_ub=np.hstack([-B, np.ones((n, 1))]), b_ub=np.zeros(n),
                  A_eq=[list(B.sum(axis=0)) + [0]], b_eq=[1], bounds=[(None, None)]*k + [(None, 1)], method='highs')
    t = -res.fun
    if t > 1e-7:
        c = [Fraction(float(x)).limit_denominator(10**4) for x in res.x[:k]]
        w = [sum(sp.Rational(c[j].numerator, c[j].denominator) * ns[j][i] for j in range(k)) for i in range(n)]
        assert all(x > 0 for x in w) and all(x == 0 for x in M * sp.Matrix(w))
        den = sp.ilcm(*[x.q for x in w]); wi = [int(x * den) for x in w]
        g = int(sp.igcd(*wi)); wi = [x // g for x in wi]
        assert all(3 * sum(wi[u] for u in H[v]) == sum(wi) for v in range(n))
        print(nm, 'dim null', k, 'REGULAR blow-up exists, m =', wi, 'n =', sum(wi), 'degree', sum(wi) // 3)
    else:
        # exact: every nullspace vector has a zero/negative coordinate.  certificate: a linear functional
        # y >= 0, y != 0 with y.B = 0  (then y.w = 0 for all w in null(M), impossible for w > 0)
        res2 = linprog([0]*n, A_eq=np.vstack([B.T, np.ones((1, n))]), b_eq=[0]*k + [1], bounds=[(0, None)]*n, method='highs')
        assert res2.status == 0
        y = [Fraction(float(x)).limit_denominator(10**4) if x > 1e-9 else Fraction(0) for x in res2.x]
        ys = sp.Matrix([sp.Rational(v.numerator, v.denominator) for v in y])
        exact = all((ys.T * v)[0] == 0 for v in ns) and any(v > 0 for v in y)
        print(nm, 'dim null', k, 'NO regular blow-up; exact certificate (y>=0, y.null=0):', exact,
              'support', [i for i in range(n) if y[i] > 0])
print('done')
print('== pairwise non-isomorphism of the exceptional graphs of equal order')
import itertools
G['F_2(0120)'] = G['F_2(0120)']
for a, b in itertools.combinations(sorted(G), 2):
    if len(G[a]) == len(G[b]):
        iso = is_iso(G[a], G[b]); print(a, b, 'n =', len(G[a]), 'isomorphic:', iso); assert not iso
print('ok')
