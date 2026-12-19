"""Second, independent library: graph utilities, Vega graphs from the verbal definition, brute-force induced-subgraph
search, and its own implementation of the embedding criterion (Proposition 9.6 of the paper).  It shares no code with
common.py / vemb.py.  Used by enum_mtf.py, enum_tf_small.py, test_criterion.py (library module, no output).
Graphs: list of adjacency bitmasks."""
import itertools, random

def from_edges(n, E):
    A = [0] * n
    for u, v in E:
        A[u] |= 1 << v; A[v] |= 1 << u
    return A

def edges(A):
    return [(u, v) for u in range(len(A)) for v in range(u + 1, len(A)) if A[u] >> v & 1]

def g6_decode(s):
    d = [ord(c) - 63 for c in s]
    n = d[0]; bits = []
    for x in d[1:]:
        for k in range(5, -1, -1): bits.append(x >> k & 1)
    A = [0] * n; t = 0
    for v in range(1, n):
        for u in range(v):
            if bits[t]: A[u] |= 1 << v; A[v] |= 1 << u
            t += 1
    return A

def g6_encode(A):
    n = len(A); bits = [A[u] >> v & 1 for v in range(1, n) for u in range(v)]
    bits += [0] * (-len(bits) % 6)
    return chr(n + 63) + ''.join(chr(63 + int(''.join(map(str, bits[k:k + 6])), 2)) for k in range(0, len(bits), 6))

def triangle_free(A):
    return all(not (A[u] & A[v]) for u, v in edges(A))

def deg(A, v): return bin(A[v]).count('1')

def induced(A, S):
    S = list(S); idx = {v: k for k, v in enumerate(S)}
    B = [0] * len(S)
    for k, v in enumerate(S):
        for w in S:
            if A[v] >> w & 1: B[k] |= 1 << idx[w]
    return B

def twin_quotient(A):
    reps = []; seen = {}
    for v in range(len(A)):
        if A[v] not in seen: seen[A[v]] = v; reps.append(v)
    return induced(A, reps)

def is_mtf(A):
    n = len(A)
    if not triangle_free(A): return False
    for u in range(n):
        for v in range(u + 1, n):
            if not (A[u] >> v & 1) and not (A[u] & A[v]): return False
    return True

# ---------------- Vega graphs from the verbal definition ----------------
def vega(i, mu=0, nu=0):
    """Upsilon_i^{mu nu}. Inner 0..3i-2 (p<q adjacent iff i<=q-p<=2i-1), outer a,b,c,u,v,w,x,y.
    Hexagon a v c u b w; x~a,b,c; y~u,v,w; x~y; R=[0,i-1]~a,u; G=[i,2i-1]~b,v; B=[2i,3i-2]~c,w.
    mu=1 deletes y, nu=1 deletes inner 2i-1.  Returns (A, labels)."""
    lab = list(range(3 * i - 1)) + list('abcuvwxy')
    E = []
    for p in range(3 * i - 1):
        for q in range(p + 1, 3 * i - 1):
            if i <= q - p <= 2 * i - 1: E.append((p, q))
    hexa = 'avcubw'
    for t in range(6): E.append((hexa[t], hexa[(t + 1) % 6]))
    for o in 'abc': E.append(('x', o))
    for o in 'uvw': E.append(('y', o))
    E.append(('x', 'y'))
    for p in range(3 * i - 1):
        cl = 0 if p < i else (1 if p < 2 * i else 2)
        for o in [('a', 'u'), ('b', 'v'), ('c', 'w')][cl]: E.append((p, o))
    keep = [l for l in lab if not ((mu and l == 'y') or (nu and l == 2 * i - 1))]
    ix = {l: k for k, l in enumerate(keep)}
    A = [0] * len(keep)
    for p, q in E:
        if p in ix and q in ix:
            A[ix[p]] |= 1 << ix[q]; A[ix[q]] |= 1 << ix[p]
    return A, keep

# ---------------- brute-force induced subgraph search ----------------
def find_induced(H, G):
    """Is H an induced subgraph of G?  Plain backtracking with degree pruning. Returns map or None."""
    n, N = len(H), len(G)
    dH = [deg(H, v) for v in range(n)]; dG = [deg(G, v) for v in range(N)]
    # order H vertices: BFS-ish by connectivity to placed ones
    order = []; rest = set(range(n))
    while rest:
        best = max(rest, key=lambda v: (sum(1 for w in order if H[v] >> w & 1), dH[v]))
        order.append(best); rest.remove(best)
    img = [None] * n; used = 0
    def rec(k):
        nonlocal used
        if k == n: return True
        v = order[k]
        cand = (1 << N) - 1 & ~used
        for w in order[:k]:
            if H[v] >> w & 1: cand &= G[img[w]]
            else: cand &= ~G[img[w]]
        while cand:
            x = cand & -cand; cand ^= x; t = x.bit_length() - 1
            if dG[t] < dH[v]: continue
            img[v] = t; used |= x
            if rec(k + 1): return True
            used ^= x
        img[v] = None
        return False
    return list(img) if rec(0) else None

# ---------------- canonical form (small n) ----------------
def canon(A):
    """Canonical certificate: refine by degree-colour partition, then try all permutations within cells."""
    n = len(A)
    col = [0] * n
    while True:
        sig = [(col[v], tuple(sorted(col[w] for w in range(n) if A[v] >> w & 1))) for v in range(n)]
        keys = sorted(set(sig)); new = [keys.index(s) for s in sig]
        if len(set(new)) == len(set(col)) and new == col: break
        if len(set(new)) == len(set(col)):
            col = new; break
        col = new
    cells = {}
    for v in range(n): cells.setdefault(col[v], []).append(v)
    cl = [cells[c] for c in sorted(cells)]
    best = None
    for perms in itertools.product(*[itertools.permutations(c) for c in cl]):
        order = [v for p in perms for v in p]
        pos = {v: k for k, v in enumerate(order)}
        code = tuple(sorted((min(pos[u], pos[v]), max(pos[u], pos[v])) for u, v in edges(A)))
        if best is None or code < best: best = code
    return (n, best)

# ---------------- embedding criterion, Proposition 9.6 (own implementation) ----------------
OUTL = 'abcuvwxy'
_OA, _ = None, None
def _outer_graph():
    A, lab = vega(2)
    ix = {l: k for k, l in enumerate(lab)}
    return {(p, q): bool(A[ix[p]] >> ix[q] & 1) for p in OUTL for q in OUTL}
OUTADJ = _outer_graph()
CLNB = [set('au'), set('bv'), set('cw')]

def acyclic(H, S, col):
    """digraph D of Proposition 9.6 on S; return topological order or None"""
    S = list(S); indeg = {s: 0 for s in S}; succ = {s: [] for s in S}
    for s in S:
        for t in S:
            if col[t] == (col[s] + 1) % 3:
                if H[s] >> t & 1: succ[s].append(t); indeg[t] += 1
                else: succ[t].append(s); indeg[s] += 1
    Q = [s for s in S if indeg[s] == 0]; out = []
    while Q:
        s = Q.pop(); out.append(s)
        for t in succ[s]:
            indeg[t] -= 1
            if indeg[t] == 0: Q.append(t)
    return out if len(out) == len(S) else None

def prop1_all(H, first=False):
    """Enumerate all type maps (Definition 9.5: outer label or colour per vertex) whose digraph D is acyclic. Vertex-by-vertex, each vertex either outer label or colour."""
    n = len(H); assign = {}; res = []
    def ok(v):
        a = assign[v]
        for u, b in assign.items():
            if u == v: continue
            e = bool(H[u] >> v & 1)
            if isinstance(a, str) and isinstance(b, str):
                if a == b or e != OUTADJ[(a, b)]: return False
            elif isinstance(a, str):
                if e != (a in CLNB[b]): return False
            elif isinstance(b, str):
                if e != (b in CLNB[a]): return False
            else:
                if a == b and e: return False
        return True
    def rec(v):
        if v == n:
            S = [s for s in assign if not isinstance(assign[s], str)]
            col = {s: assign[s] for s in S}
            o = acyclic(H, S, col)
            if o is not None:
                res.append((dict(assign), o)); return first
            return False
        for a in list(OUTL) + [0, 1, 2]:
            assign[v] = a
            if ok(v):
                if rec(v + 1): return True
            del assign[v]
        return False
    rec(0)
    return res

def realise(H, cert):
    """explicit embedding into Upsilon_i^{00}, i = |S|+2 (min 2), via own key placement; verified."""
    assign, order = cert
    k = len(order); i = max(2, k + 2)
    # keys*4: R r -> 4r+4i-2 ; G g -> 4g ; B b -> 4b-4i+1
    cur = 4 * i  # keys >= i+1/4 means 4key >= 4i+1
    img = {}
    for s in order:
        c = assign[s]; want = {0: 2, 1: 0, 2: 1}[c]
        x = cur + 1
        while x % 4 != want: x += 1
        cur = x
        img[s] = {0: (x - 4 * i + 2) // 4, 1: x // 4, 2: (x + 4 * i - 1) // 4}[c]
    G, lab = vega(i)
    ix = {l: t for t, l in enumerate(lab)}
    phi = [None] * len(H)
    for v, a in assign.items():
        phi[v] = ix[a] if isinstance(a, str) else ix[img[v]]
        if not isinstance(a, str):
            p = img[v]; assert (0 if p < i else 1 if p < 2 * i else 2) == a and 0 <= p <= 3 * i - 2
    assert len(set(phi)) == len(H)
    for u in range(len(H)):
        for v in range(len(H)):
            if u != v: assert bool(H[u] >> v & 1) == bool(G[phi[u]] >> phi[v] & 1)
    return i, phi
