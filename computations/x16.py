"""Computation C5 of the paper (R4 part, proof of Theorem 6.7): the 8 port types of the Chvatal graph R4 and the
256 graphs D(P) built from R4 and a subset P of the port types; prints the subsets P for which D(P) is isomorphic
to X16 or L6, and checks that L2, L3 have no admissible 15-vertex blow-up with one doubled vertex.
usage: python3 x16.py > out/x16.log"""
from order4 import *
R=PATTERNS['R4']; var=[v for v in all_variants() if v.name=='R4'][0]
types=var.types(); clone=[frozenset(R[v]) for v in range(12)]
port=sorted([T for T in types if T not in clone], key=sorted)
for mask in range(256):
    P=[port[i] for i in range(8) if mask>>i&1]
    n=12+len(P); T=clone+P
    H=from_edges(n,[(i,j) for i in range(n) for j in range(i+1,n) if not (T[i]&T[j])])
    for nm in ('X16','L6'):
        s=X16 if nm=='X16' else SPORADIC['L6']
        if n==16 and is_iso(H,g6_decode(s)): print(nm,[sorted(t) for t in P], g6_encode(H))
print('R4 adjacency', {v:sorted(R[v]) for v in range(12)})
# L2 with 15 vertices? any single doubling
for nm in ('L2','L3'):
    H=g6_decode(SPORADIC[nm])
    for v in range(14):
        m=[1]*14; m[v]=2
        if all(x>=0 for x in M_times(H,m)): print(nm,'15-vertex blow-up exists',v)
print('done')
