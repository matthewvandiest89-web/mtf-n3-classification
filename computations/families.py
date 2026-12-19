"""Explicit constructions of every graph named in Theorem A of the paper (library module, no output).  Own code."""
from lib import *

def andrasfai(k):
    n = 3 * k - 1
    return from_edges(n, [(i, j) for i in range(n) for j in range(i + 1, n) if k <= (j - i) % n <= 2 * k - 1])

def word_graph(n):
    """W_n : vertices 0..n-1, i ~ j iff |i-j| = 1 (mod 3)"""
    return from_edges(n, [(i, j) for i in range(n) for j in range(i + 1, n) if (j - i) % 3 == 1])

def vega(i, mu, nu):
    """Vega graph Upsilon_i^{mu nu} as defined in Luczak-Polcyn-Reiher, arXiv:2406.10745, Section 4:
    Gamma_i on Z/(3i-1) with red {0..i-1}, green {i..2i-1}, blue {2i..3i-2}; hexagon a v c u b w;
    a,u ~ red; b,v ~ green; c,w ~ blue; x ~ a,b,c; y ~ u,v,w; x ~ y.  mu=1: delete y; nu=1: delete 2i-1."""
    assert i >= 2
    n0 = 3 * i - 1
    names = list(range(n0)) + ['a', 'v', 'c', 'u', 'b', 'w', 'x', 'y']
    E = [(p, q) for p in range(n0) for q in range(p + 1, n0) if i <= (q - p) % n0 <= 2 * i - 1]
    hexa = ['a', 'v', 'c', 'u', 'b', 'w']
    E += [(hexa[t], hexa[(t + 1) % 6]) for t in range(6)]
    red, green, blue = range(0, i), range(i, 2 * i), range(2 * i, 3 * i - 1)
    for h, cls in (('a', red), ('u', red), ('b', green), ('v', green), ('c', blue), ('w', blue)):
        E += [(h, p) for p in cls]
    E += [('x', 'a'), ('x', 'b'), ('x', 'c'), ('y', 'u'), ('y', 'v'), ('y', 'w'), ('x', 'y')]
    drop = set()
    if mu: drop.add('y')
    if nu: drop.add(2 * i - 1)
    keep = [v for v in names if v not in drop]
    idx = {v: t for t, v in enumerate(keep)}
    return from_edges(len(keep), [(idx[p], idx[q]) for p, q in E if p in idx and q in idx])

def tower(L, p):
    """T(L,p): hexagon h0..h5 (vertices 0..5), then the vertices of L; m ~ h_{p(m)}, h_{p(m)+3}."""
    n = 6 + len(L)
    E = [(t, (t + 1) % 6) for t in range(6)]
    for m in range(len(L)):
        E += [(6 + m, p[m] % 3), (6 + m, p[m] % 3 + 3)]
        E += [(6 + m, 6 + u) for u in L[m] if m < u]
    return from_edges(n, E)

def fat_word_graph(sizes, groups):
    """General fat tower with staircase corners.
    sizes = (r1, r2, r3): staircase size at positions 1,2,3 (0 = no extras).
    groups = list (in the order of the port word) of pairs (cls, labels): cls in {1,2,3} the port class,
             labels = sorted list of block labels 0..r_cls present in the group (one port per label).
    Vertices: a1,a2,a3,u1,u2,u3, extras v^k_i, x^k_j, then ports in word order.
    Returns (adj, names)."""
    names = ['a1', 'a2', 'a3', 'u1', 'u2', 'u3']
    A = {1: ['a1'], 2: ['a2'], 3: ['a3']}; U = {1: [], 2: [], 3: []}
    for k in (1, 2, 3):
        r = sizes[k - 1]
        for i in range(1, r + 1):
            names.append('v%d_%d' % (k, i)); A[k].append(names[-1])
        for j in range(1, r + 1):
            names.append('x%d_%d' % (k, j)); U[k].append(names[-1])
        U[k].append('u%d' % k)       # x_{r+1} = u_k ; A[k][i] = v_i (v_0 = a_k), U[k][j-1] = x_j
    ports = []
    for gi, (cls, labels) in enumerate(groups):
        for l in labels:
            nm = 'z%d_g%d_l%d' % (cls, gi, l)
            names.append(nm); ports.append((nm, cls, gi, l))
    idx = {v: t for t, v in enumerate(names)}
    E = set()
    def add(p, q): E.add((min(idx[p], idx[q]), max(idx[p], idx[q])))
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            if j != k:
                for p in A[j]:
                    for q in U[k]: add(p, q)
    for k in (1, 2, 3):
        r = sizes[k - 1]
        for i in range(0, r + 1):
            for j in range(1, r + 2):
                if j <= i: add(A[k][i], U[k][j - 1])
    for (nm, cls, gi, l) in ports:
        r = sizes[cls - 1]
        for i in range(0, l + 1): add(nm, A[cls][i])              # v_0..v_l
        for j in range(l + 1, r + 2): add(nm, U[cls][j - 1])      # x_{l+1}..x_{r+1}
    for a in range(len(ports)):
        for b in range(len(ports)):
            (n1, c1, g1, _), (n2, c2, g2, _) = ports[a], ports[b]
            if g1 < g2 and c2 == c1 % 3 + 1: add(n1, n2)          # class k before class k+1  => adjacent
    return from_edges(len(names), sorted(E)), names

def F(r, word):
    """F_r(word), word in {'120','0120','1201','01201'}: staircase of size r at position 3 (class written 2),
    one group with all labels; classes 0,1 (positions 1,2) singleton groups."""
    groups = []
    for ch in word:
        if ch == '2': groups.append((3, list(range(r + 1))))
        else: groups.append((int(ch) + 1, [0]))
    return fat_word_graph((0, 0, r), groups)

SPORADIC = {
    'L1 (Chvatal)': 'Ks`IB?sL_u@[',
    'L2': 'MsaAR@g[@cA{BU@{?',
    'L3': 'MsaC?`?]BID{Ei@{?',
    'L4': 'NsaCA@c\\boFwEwAK?xG',
    'L5': 'OsaCA`a]BsN_JoFG?n?Ei',
    'L6': 'OsaCAHcWB_FGEWE{@^?K{',
}
X16 = 'OsaCB@G[BoBwLGDw@YONo'

def chvatal():
    """Chvatal graph, standard description: outer cycle 0..11? -- we use the LCF-free classical edge list."""
    E = [(0, 1), (0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (3, 7), (3, 9),
         (4, 5), (4, 8), (5, 10), (5, 11), (6, 10), (6, 11), (7, 8), (7, 11), (8, 10), (9, 10), (9, 11)]
    return from_edges(12, E)
