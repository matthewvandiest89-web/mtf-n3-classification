"""Common helpers for the delta = n/3 classification checks.  Own code; no nauty/geng.

Graphs are lists of neighbour *sets* (adj[v] = set of neighbours), vertices 0..n-1.
All decisions about weights are made in exact arithmetic (Python ints / fractions.Fraction);
floating-point LPs are used only to *propose* certificates, which are then checked exactly.
"""
from fractions import Fraction as Fr
from itertools import combinations
import numpy as np

# ----------------------------------------------------------------------------- graph6
def g6_decode(s):
    s = s.strip()
    data = [ord(ch) - 63 for ch in s]
    if data[0] <= 62:
        n, data = data[0], data[1:]
    else:
        n = (data[1] << 12) | (data[2] << 6) | data[3]
        data = data[4:]
    bits = []
    for d in data:
        for i in range(5, -1, -1):
            bits.append((d >> i) & 1)
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j); adj[j].add(i)
            k += 1
    return adj

def g6_encode(adj):
    n = len(adj)
    assert n <= 62
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if j in adj[i] else 0)
    while len(bits) % 6:
        bits.append(0)
    out = [chr(n + 63)]
    for i in range(0, len(bits), 6):
        v = 0
        for b in bits[i:i + 6]:
            v = (v << 1) | b
        out.append(chr(v + 63))
    return ''.join(out)

def from_edges(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        assert a != b
        adj[a].add(b); adj[b].add(a)
    return adj

def edges_of(adj):
    return [(i, j) for i in range(len(adj)) for j in adj[i] if i < j]

def induced(adj, S):
    S = list(S); idx = {v: i for i, v in enumerate(S)}
    return [set(idx[u] for u in adj[v] if u in idx) for v in S]

def blowup(adj, mult):
    """replace vertex v by mult[v] >= 1 independent copies"""
    cls = []; n = 0
    for v in range(len(adj)):
        cls.append(list(range(n, n + mult[v]))); n += mult[v]
    out = [set() for _ in range(n)]
    for v in range(len(adj)):
        for u in adj[v]:
            for a in cls[v]:
                out[a].update(cls[u])
    return out

# ----------------------------------------------------------------------------- basic properties
def triangle_free(adj):
    return all(not (adj[u] & adj[v]) for u in range(len(adj)) for v in adj[u] if u < v)

def maximal_tf(adj):
    """triangle-free and every non-adjacent pair has a common neighbour"""
    n = len(adj)
    if not triangle_free(adj):
        return False
    return all((v in adj[u]) or (adj[u] & adj[v]) for u in range(n) for v in range(u + 1, n))

def twin_pairs(adj):
    n = len(adj)
    return [(u, v) for u in range(n) for v in range(u + 1, n) if adj[u] == adj[v]]

def twin_free(adj):
    return not twin_pairs(adj)

def twin_quotient(adj):
    """returns (quotient graph, multiplicities, class index of every vertex)"""
    n = len(adj); key = {}; cls = [0] * n; reps = []
    for v in range(n):
        k = frozenset(adj[v])
        if k not in key:
            key[k] = len(reps); reps.append(v)
        cls[v] = key[k]
    q = [set(cls[u] for u in adj[r]) for r in reps]
    mult = [cls.count(i) for i in range(len(reps))]
    return q, mult, cls

def colourable(adj, k):
    """exact k-colourability by SAT (python-sat); returns a colouring or None"""
    from pysat.solvers import Cadical153
    n = len(adj)
    var = lambda v, c: v * k + c + 1
    s = Cadical153()
    for v in range(n):
        s.add_clause([var(v, c) for c in range(k)])
    for (u, v) in edges_of(adj):
        for c in range(k):
            s.add_clause([-var(u, c), -var(v, c)])
    # symmetry breaking on one edge (if any)
    E = edges_of(adj)
    if E and k >= 2:
        s.add_clause([var(E[0][0], 0)]); s.add_clause([var(E[0][1], 1)])
    ok = s.solve()
    if not ok:
        s.delete(); return None
    model = set(x for x in s.get_model() if x > 0)
    s.delete()
    col = [next(c for c in range(k) if var(v, c) in model) for v in range(n)]
    assert all(col[u] != col[v] for u, v in E)
    return col

def chromatic_number(adj, kmax=6):
    if not edges_of(adj):
        return 1
    for k in range(2, kmax + 1):
        if colourable(adj, k) is not None:
            return k
    raise ValueError

def is_iso(a, b):
    import networkx as nx
    if len(a) != len(b) or sorted(map(len, a)) != sorted(map(len, b)):
        return False
    return nx.is_isomorphic(nx.Graph(edges_of(a)), nx.Graph(edges_of(b))) if edges_of(a) else not edges_of(b)

def invariant(adj):
    """cheap isomorphism invariant"""
    n = len(adj)
    deg = [len(a) for a in adj]
    return (n, tuple(sorted((deg[v], tuple(sorted(deg[u] for u in adj[v]))) for v in range(n))))

# ----------------------------------------------------------------------------- hexagons
def induced_hexagons(adj):
    """all induced 6-cycles as tuples (h0..h5) in cyclic order, each cycle once (h0 minimal, h1 < h5)"""
    n = len(adj); out = []
    for h0 in range(n):
        for h1 in adj[h0]:
            if h1 < h0: continue
            for h5 in adj[h0]:
                if h5 <= h1: continue
                # h1 !~ h5 automatically (triangle-free not assumed): check
                if h5 in adj[h1]: continue
                for h2 in adj[h1]:
                    if h2 <= h0 or h2 in adj[h0] or h2 in adj[h5] or h2 == h5: continue
                    for h4 in adj[h5]:
                        if h4 <= h0 or h4 in adj[h0] or h4 in adj[h1] or h4 in adj[h2] or h4 == h2 or h4 == h1: continue
                        for h3 in adj[h2] & adj[h4]:
                            if h3 <= h0 or h3 in adj[h0] or h3 in adj[h1] or h3 in adj[h5]: continue
                            out.append((h0, h1, h2, h3, h4, h5))
    return out

def hexagon_frames(adj):
    """induced 6-cycles on which every vertex has exactly two neighbours"""
    return [h for h in induced_hexagons(adj) if all(len(adj[y] & set(h)) == 2 for y in range(len(adj)))]

def frame_is_strict(adj, h):
    """h a hexagon frame.  strict  <=>  every vertex outside h sees an antipodal pair of h"""
    pos = {v: i for i, v in enumerate(h)}
    for y in range(len(adj)):
        if y in pos: continue
        a, b = sorted(pos[u] for u in adj[y] & set(h))
        if b - a != 3:
            return False
    return True

# ----------------------------------------------------------------------------- exact linear algebra / LP
def M_times(adj, c):
    """(3A - J) c for an integer/Fraction vector c:  3*(Ac)_v - sum(c)"""
    s = sum(c)
    return [3 * sum(c[u] for u in adj[v]) - s for v in range(len(adj))]

def to_int_vector(x):
    """scale a Fraction vector to a primitive non-negative integer vector"""
    from math import gcd
    den = 1
    for f in x:
        den = den * f.denominator // gcd(den, f.denominator)
    v = [int(f * den) for f in x]
    g = 0
    for a in v: g = gcd(g, a)
    return [a // g for a in v] if g else v

def exact_simplex_max(cobj, A, b):
    """maximise cobj.x subject to A x = b, x >= 0 (b >= 0 required), exact Fractions, Bland's rule.
    returns (status, x) with status in {'optimal','infeasible','unbounded'}"""
    m = len(A); n = len(cobj)
    assert all(bi >= 0 for bi in b)
    # phase 1: artificials
    T = [[Fr(v) for v in A[i]] + [Fr(1) if j == i else Fr(0) for j in range(m)] + [Fr(b[i])] for i in range(m)]
    basis = [n + i for i in range(m)]
    def run(cost, ncols):
        # reduced-cost row z_j - c_j ; maximise
        while True:
            # compute reduced costs
            cb = [cost[bv] for bv in basis]
            enter = -1
            for j in range(ncols):
                if j in basis: continue
                red = cost[j] - sum(cb[i] * T[i][j] for i in range(m) if T[i][j])
                if red > 0:
                    enter = j; break
            if enter < 0:
                return 'optimal'
            best = None; leave = -1
            for i in range(m):
                if T[i][enter] > 0:
                    ratio = T[i][-1] / T[i][enter]
                    if best is None or ratio < best or (ratio == best and basis[i] < basis[leave]):
                        best = ratio; leave = i
            if leave < 0:
                return 'unbounded'
            piv = T[leave][enter]
            T[leave] = [v / piv for v in T[leave]]
            for i in range(m):
                if i != leave and T[i][enter]:
                    f = T[i][enter]
                    T[i] = [a - f * p for a, p in zip(T[i], T[leave])]
            basis[leave] = enter
    cost1 = [Fr(0)] * n + [Fr(-1)] * m
    run(cost1, n + m)
    if sum(T[i][-1] for i in range(m) if basis[i] >= n) != 0:
        return 'infeasible', None
    # drive artificials out of the basis
    for i in range(m):
        if basis[i] >= n:
            for j in range(n):
                if T[i][j] != 0 and j not in basis:
                    piv = T[i][j]
                    T[i] = [v / piv for v in T[i]]
                    for i2 in range(m):
                        if i2 != i and T[i2][j]:
                            f = T[i2][j]
                            T[i2] = [a - f * p for a, p in zip(T[i2], T[i])]
                    basis[i] = j
                    break
    cost2 = [Fr(c) for c in cobj] + [Fr(-10**9)] * m   # artificials stay at zero (they are zero rows now)
    # remove artificial columns from consideration
    st = run(cost2, n)
    if st != 'optimal':
        return st, None
    x = [Fr(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][-1]
    return 'optimal', x

def _float_lp(c, A_ub=None, b_ub=None, A_eq=None, b_eq=None, bounds=None):
    from scipy.optimize import linprog
    return linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')

def _rationalise(x, maxden):
    return [Fr(float(v)).limit_denominator(maxden) if v > 1e-11 else Fr(0) for v in x]

# -- the three exact questions --------------------------------------------------------------------
def check_full_support_point(adj, w):
    """w integer vector, all > 0, with 3(Aw)_v >= sum(w) for every v"""
    return all(isinstance(a, int) and a > 0 for a in w) and all(m >= 0 for m in M_times(adj, w))

def check_strict_point(adj, w):
    return all(isinstance(a, int) and a > 0 for a in w) and all(m > 0 for m in M_times(adj, w))

def check_near_frame(adj, c):
    """integer c >= 0, c != 0, 3(Ac)_v <= sum(c) for all v.  Returns list of deficient vertices (strict <)."""
    assert all(isinstance(a, int) and a >= 0 for a in c) and any(c)
    Mc = M_times(adj, c)
    assert all(m <= 0 for m in Mc)
    return [v for v, m in enumerate(Mc) if m < 0]

def find_full_support_point(adj, exact_fallback=True):
    """returns an integer vector w > 0 with (3A-J)w >= 0, or None.  (None is *not* a proof of absence.)"""
    n = len(adj)
    A = np.zeros((n, n))
    for v in range(n):
        for u in adj[v]: A[v, u] = 1.0
    M = 3 * A - 1.0
    # maximise s : w >= s, M w >= 0, sum w = 1
    c = np.zeros(n + 1); c[-1] = -1.0
    Aub = np.zeros((2 * n, n + 1)); bub = np.zeros(2 * n)
    Aub[:n, :n] = -M
    Aub[n:, :n] = -np.eye(n); Aub[n:, n] = 1.0
    Aeq = np.zeros((1, n + 1)); Aeq[0, :n] = 1.0
    r = _float_lp(c, Aub, bub, Aeq, [1.0], [(0, None)] * (n + 1))
    if r.status == 0 and -r.fun > 1e-9:
        for maxden in (60, 360, 2520, 10**5, 10**7):
            w = to_int_vector(_rationalise(r.x[:n], maxden))
            if check_full_support_point(adj, w):
                return w
    if not exact_fallback:
        return None
    # exact LP:  variables w (n), s, slack1 (n) for Mw - e1 = 0, slack2 (n) for w - s - e2 = 0 ; sum w = 1
    N = n + 1 + 2 * n
    rows = []; rhs = []
    for v in range(n):
        row = [0] * N
        for u in range(n): row[u] = (3 if u in adj[v] else 0) - 1
        row[n + 1 + v] = -1
        rows.append(row); rhs.append(0)
    for v in range(n):
        row = [0] * N
        row[v] = 1; row[n] = -1; row[2 * n + 1 + v] = -1
        rows.append(row); rhs.append(0)
    rows.append([1] * n + [0] * (N - n)); rhs.append(1)
    cobj = [0] * N; cobj[n] = 1
    st, x = exact_simplex_max(cobj, rows, rhs)
    if st == 'optimal' and x[n] > 0:
        w = to_int_vector(x[:n])
        assert check_full_support_point(adj, w)
        return w
    return None

def find_near_frame(adj, want='deficient', exact_fallback=True):
    """want='deficient': integer c>=0 with (3A-J)c <= 0 and at least one strict inequality  (=> no full-support point)
       want='any'      : integer c>=0, c != 0, with (3A-J)c <= 0                             (=> t* <= 1/3)
       want='strict'   : integer c>=0 with (3A-J)c < 0 everywhere                             (=> t* < 1/3)
       returns c or None"""
    n = len(adj)
    A = np.zeros((n, n))
    for v in range(n):
        for u in adj[v]: A[v, u] = 1.0
    M = 3 * A - 1.0
    def ok(c):
        if not any(c): return False
        Mc = M_times(adj, c)
        if any(m > 0 for m in Mc): return False
        if want == 'deficient': return any(m < 0 for m in Mc)
        if want == 'strict': return all(m < 0 for m in Mc)
        return True
    if want == 'strict':
        # maximise s: M c + s <= 0, sum c = 1
        cc = np.zeros(n + 1); cc[-1] = -1.0
        Aub = np.hstack([M, np.ones((n, 1))])
        Aeq = np.zeros((1, n + 1)); Aeq[0, :n] = 1.0
        r = _float_lp(cc, Aub, np.zeros(n), Aeq, [1.0], [(0, None)] * n + [(0, None)])
    else:
        # maximise sum d : M c + d = 0, d >= 0, sum c = 1
        cc = np.concatenate([np.zeros(n), -np.ones(n) if want == 'deficient' else np.zeros(n)])
        Aeq = np.zeros((n + 1, 2 * n)); Aeq[:n, :n] = M; Aeq[:n, n:] = np.eye(n); Aeq[n, :n] = 1.0
        beq = np.zeros(n + 1); beq[n] = 1.0
        r = _float_lp(cc, None, None, Aeq, beq, [(0, None)] * (2 * n))
    if r.status == 0:
        for maxden in (12, 60, 360, 2520, 10**5, 10**7):
            c = to_int_vector(_rationalise(r.x[:n], maxden))
            if ok(c):
                return c
    if not exact_fallback:
        return None
    if want == 'strict':
        N = n + 1 + n
        rows = []; rhs = []
        for v in range(n):
            row = [0] * N
            for u in range(n): row[u] = (3 if u in adj[v] else 0) - 1
            row[n] = 1; row[n + 1 + v] = 1
            rows.append(row); rhs.append(0)
        rows.append([1] * n + [0] * (N - n)); rhs.append(1)
        cobj = [0] * N; cobj[n] = 1
    else:
        N = 2 * n
        rows = []; rhs = []
        for v in range(n):
            row = [0] * N
            for u in range(n): row[u] = (3 if u in adj[v] else 0) - 1
            row[n + v] = 1
            rows.append(row); rhs.append(0)
        rows.append([1] * n + [0] * n); rhs.append(1)
        cobj = [0] * n + ([1] * n if want == 'deficient' else [0] * n)
    st, x = exact_simplex_max(cobj, rows, rhs)
    if st == 'optimal':
        c = to_int_vector(x[:n])
        if ok(c): return c
    return None

def find_strict_point(adj, exact_fallback=True):
    """integer w > 0 with (3A-J) w > 0 everywhere (=> t* > 1/3), or None"""
    n = len(adj)
    A = np.zeros((n, n))
    for v in range(n):
        for u in adj[v]: A[v, u] = 1.0
    c = np.zeros(n + 1); c[-1] = -1.0
    Aub = np.hstack([-A, np.ones((n, 1))])
    Aeq = np.zeros((1, n + 1)); Aeq[0, :n] = 1.0
    r = _float_lp(c, Aub, np.zeros(n), Aeq, [1.0], [(0, None)] * n + [(None, None)])
    if r.status == 0 and -r.fun > 1 / 3 + 1e-9:
        x = np.array(r.x[:n]); eps = min(0.05, (-r.fun - 1 / 3) / 4)
        x = (1 - eps) * x + eps / n
        for maxden in (360, 2520, 10**5, 10**7):
            w = to_int_vector(_rationalise(x, maxden))
            if check_strict_point(adj, w):
                return w
    if not exact_fallback:
        return None
    # exact: maximise t s.t. A w - t - e = 0, sum w = 1   (t >= 0 is fine)
    N = n + 1 + n
    rows = []; rhs = []
    for v in range(n):
        row = [0] * N
        for u in adj[v]: row[u] = 1
        row[n] = -1; row[n + 1 + v] = -1
        rows.append(row); rhs.append(0)
    rows.append([1] * n + [0] * (N - n)); rhs.append(1)
    cobj = [0] * N; cobj[n] = 1
    st, x = exact_simplex_max(cobj, rows, rhs)
    if st == 'optimal' and x[n] > Fr(1, 3):
        w = [(1 - Fr(1, 1000)) * a + Fr(1, 1000 * n) for a in x[:n]]
        k = 1000
        while True:
            w = [(1 - Fr(1, k)) * a + Fr(1, k * n) for a in x[:n]]
            wi = to_int_vector(w)
            if check_strict_point(adj, wi): return wi
            k *= 10
    return None

def classify_weights(adj):
    """Exact verdict for a graph H (any graph):
       ('above', w)            : integer w>0 with all 3(Aw)_v > sum w                      [t* > 1/3]
       ('boundary', w, c)      : integer w>0 with 3Aw >= sum w, and c>=0 nonzero with 3Ac <= sum c   [t* = 1/3, full support]
       ('nofull_eq', w0, c)    : w0 >= 0 nonzero with 3Aw0 >= sum, c deficient near-frame   [t* = 1/3, no full-support point]
       ('below', c)            : c with 3Ac < sum c everywhere                              [t* < 1/3]
    every certificate is re-checked here in integer arithmetic."""
    n = len(adj)
    w = find_strict_point(adj, exact_fallback=False)
    if w is not None:
        assert check_strict_point(adj, w)
        return ('above', w)
    c = find_near_frame(adj, 'strict', exact_fallback=False)
    if c is not None:
        assert all(m < 0 for m in M_times(adj, c)) and all(a >= 0 for a in c)
        return ('below', c)
    # t* is (numerically) 1/3 : decide exactly
    w = find_full_support_point(adj, exact_fallback=False)
    if w is not None:
        c = find_near_frame(adj, 'any')
        if c is not None:
            assert check_full_support_point(adj, w) and check_near_frame(adj, c) == []
            return ('boundary', w, c)
    c = find_near_frame(adj, 'deficient', exact_fallback=False)
    if c is not None:
        assert check_near_frame(adj, c)
        w0 = find_nonneg_point(adj)
        if w0 is not None:
            return ('nofull_eq', w0, c)
    # fall back to fully exact LPs
    w = find_strict_point(adj)
    if w is not None: return ('above', w)
    c = find_near_frame(adj, 'strict')
    if c is not None: return ('below', c)
    w = find_full_support_point(adj)
    if w is not None:
        c = find_near_frame(adj, 'any'); assert c is not None and check_near_frame(adj, c) == []
        return ('boundary', w, c)
    c = find_near_frame(adj, 'deficient'); assert c is not None and check_near_frame(adj, c)
    w0 = find_nonneg_point(adj); assert w0 is not None
    return ('nofull_eq', w0, c)

def find_nonneg_point(adj):
    """integer w >= 0, nonzero, with (3A-J)w >= 0   (=> t* >= 1/3)"""
    n = len(adj)
    A = np.zeros((n, n))
    for v in range(n):
        for u in adj[v]: A[v, u] = 1.0
    M = 3 * A - 1.0
    Aeq = np.ones((1, n))
    r = _float_lp(np.zeros(n), -M, np.zeros(n), Aeq, [1.0], [(0, None)] * n)
    def ok(w): return any(w) and all(a >= 0 for a in w) and all(m >= 0 for m in M_times(adj, w))
    if r.status == 0:
        for maxden in (12, 60, 360, 2520, 10**5, 10**7):
            w = to_int_vector(_rationalise(r.x, maxden))
            if ok(w): return w
    N = 2 * n
    rows = []; rhs = []
    for v in range(n):
        row = [0] * N
        for u in range(n): row[u] = (3 if u in adj[v] else 0) - 1
        row[n + v] = -1
        rows.append(row); rhs.append(0)
    rows.append([1] * n + [0] * n); rhs.append(1)
    st, x = exact_simplex_max([0] * N, rows, rhs)
    if st == 'optimal':
        w = to_int_vector(x[:n]); assert ok(w); return w
    return None
