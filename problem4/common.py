"""Self-contained graph utilities (no networkx, no project lib) for the Problem-4 checks (library module).
Graphs are lists of adjacency bitmasks: adj[v] is an int whose bit u is set iff u ~ v."""
import itertools

def g6_decode(s):
    data = [ord(c) - 63 for c in s.strip()]
    n = data[0]; data = data[1:]
    assert n < 63
    bits = []
    for d in data:
        bits += [(d >> (5 - k)) & 1 for k in range(6)]
    adj = [0] * n; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i] |= 1 << j; adj[j] |= 1 << i
            k += 1
    return adj

def from_edges(n, edges):
    adj = [0] * n
    for a, b in edges:
        assert a != b
        adj[a] |= 1 << b; adj[b] |= 1 << a
    return adj

def deg(adj, v): return bin(adj[v]).count('1')

def triangle_free(adj):
    return all(adj[u] & adj[v] == 0 for u in range(len(adj)) for v in range(u) if adj[u] >> v & 1)

def maximal_tf(adj):
    n = len(adj)
    return triangle_free(adj) and all((adj[u] >> v & 1) or (adj[u] & adj[v]) for u in range(n) for v in range(u))

def colourable(adj, k):
    """Backtracking k-colouring; returns a colouring or None."""
    n = len(adj)
    order = sorted(range(n), key=lambda v: -deg(adj, v))
    col = [-1] * n
    def rec(i):
        if i == n: return True
        v = order[i]
        used = {col[u] for u in range(n) if adj[v] >> u & 1}
        for c in range(k):
            if c not in used:
                col[v] = c
                if rec(i + 1): return True
        col[v] = -1
        return False
    return list(col) if rec(0) else None

def induced_embeddings(F, V, first_only=True):
    """All injective maps phi: V(F) -> V(V) with u~v in F iff phi(u)~phi(v) in V (induced copies)."""
    k, N = len(F), len(V)
    full = (1 << N) - 1
    # order F's vertices so each one (after the first) has a mapped neighbour if possible (BFS)
    order = []; seen = 0
    for s in range(k):
        if seen >> s & 1: continue
        queue = [s]; seen |= 1 << s
        while queue:
            v = queue.pop(0); order.append(v)
            for u in range(k):
                if F[v] >> u & 1 and not seen >> u & 1:
                    seen |= 1 << u; queue.append(u)
    phi = [-1] * k
    out = []
    def rec(i, used):
        if i == k:
            out.append(list(phi)); return first_only
        v = order[i]
        cand = full & ~used
        for j in range(i):
            w = order[j]
            if F[v] >> w & 1: cand &= V[phi[w]]
            else: cand &= ~V[phi[w]]
        while cand:
            x = (cand & -cand).bit_length() - 1; cand &= cand - 1
            phi[v] = x
            if rec(i + 1, used | (1 << x)): return True
        phi[v] = -1
        return False
    rec(0, 0)
    return out

def check_induced(F, V, phi):
    k = len(F)
    assert len(set(phi)) == k
    return all(((F[a] >> b) & 1) == ((V[phi[a]] >> phi[b]) & 1) for a in range(k) for b in range(k) if a != b)

def is_iso(A, B):
    if len(A) != len(B) or sorted(map(lambda v: deg(A, v), range(len(A)))) != sorted(map(lambda v: deg(B, v), range(len(B)))):
        return None
    e = induced_embeddings(A, B)
    return e[0] if e else None

def twin_quotient(adj):
    classes = {}
    for v in range(len(adj)):
        classes.setdefault(adj[v], []).append(v)
    reps = [c[0] for c in classes.values()]
    sizes = [len(c) for c in classes.values()]
    Q = [0] * len(reps)
    for a, ra in enumerate(reps):
        for b, rb in enumerate(reps):
            if adj[ra] >> rb & 1: Q[a] |= 1 << b
    return Q, sizes

def blowup(H, m):
    idx = []
    for v in range(len(H)):
        idx += [v] * m[v]
    n = len(idx)
    adj = [0] * n
    for p in range(n):
        for q in range(n):
            if H[idx[p]] >> idx[q] & 1: adj[p] |= 1 << q
    return adj, idx

def vega(i, mu, nu):
    """Vega graph Upsilon_i^{mu nu}, built from the verbal definition (Li-Li p.2 / LPR / paper Def. 2.9).
    Returns (adj, labels). Inner vertices 0..3i-2; outer 'a','v','c','u','b','w','x','y'."""
    m = 3 * i - 1
    labels = list(range(m)) + ['a', 'v', 'c', 'u', 'b', 'w', 'x', 'y']
    pos = {l: p for p, l in enumerate(labels)}
    E = []
    for p in range(m):
        for q in range(p + 1, m):
            if i <= (q - p) % m <= 2 * i - 1: E.append((p, q))
    hexa = ['a', 'v', 'c', 'u', 'b', 'w']
    for t in range(6): E.append((pos[hexa[t]], pos[hexa[(t + 1) % 6]]))
    for p in range(m):
        cls = 0 if p < i else (1 if p < 2 * i else 2)
        for o in [('a', 'u'), ('b', 'v'), ('c', 'w')][cls]: E.append((p, pos[o]))
    E += [(pos['x'], pos['y'])] + [(pos['x'], pos[o]) for o in 'abc'] + [(pos['y'], pos[o]) for o in 'uvw']
    adj = from_edges(len(labels), E)
    drop = []
    if mu: drop.append(pos['y'])
    if nu: drop.append(pos[2 * i - 1])
    return induced(adj, [p for p in range(len(labels)) if p not in drop]), [labels[p] for p in range(len(labels)) if p not in drop]

def vega_li_li(i, mu, nu):
    """Same, but literally with Li-Li's 6-cycle a w b u c v a (to compare with vega())."""
    m = 3 * i - 1
    labels = list(range(m)) + ['a', 'w', 'b', 'u', 'c', 'v', 'x', 'y']
    pos = {l: p for p, l in enumerate(labels)}
    E = [(p, q) for p in range(m) for q in range(p + 1, m) if ((q - p) % m) in range(i, 2 * i)]
    cyc = ['a', 'w', 'b', 'u', 'c', 'v']
    E += [(pos[cyc[t]], pos[cyc[(t + 1) % 6]]) for t in range(6)]
    E += [(pos['x'], pos[o]) for o in 'abc'] + [(pos['y'], pos[o]) for o in 'uvw'] + [(pos['x'], pos['y'])]
    for p in range(0, i): E += [(p, pos['a']), (p, pos['u'])]
    for p in range(i, 2 * i): E += [(p, pos['b']), (p, pos['v'])]
    for p in range(2 * i, 3 * i - 1): E += [(p, pos['c']), (p, pos['w'])]
    adj = from_edges(len(labels), E)
    drop = []
    if mu: drop.append(pos['y'])
    if nu: drop.append(pos[2 * i - 1])
    keep = [p for p in range(len(labels)) if p not in drop]
    return induced(adj, keep), [labels[p] for p in keep]

def induced(adj, keep):
    r = {v: k for k, v in enumerate(keep)}
    out = [0] * len(keep)
    for v in keep:
        for u in keep:
            if adj[v] >> u & 1: out[r[v]] |= 1 << r[u]
    return out

def edgeset(adj, labels):
    return {frozenset((labels[u], labels[v])) for u in range(len(adj)) for v in range(u) if adj[u] >> v & 1}
