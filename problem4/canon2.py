"""Canonical labelling by individualisation-refinement (exhaustive search tree, no pruning by automorphisms).
Library module (no output); canon(A) returns a certificate equal for two graphs iff they are isomorphic."""
def refine(A, col):
    n = len(A)
    while True:
        sig = [(col[v], tuple(sorted(col[w] for w in range(n) if A[v] >> w & 1))) for v in range(n)]
        keys = sorted(set(sig)); new = [keys.index(s) for s in sig]
        if len(keys) == len(set(col)): return new
        col = new
def canon(A):
    n = len(A); best = [None]
    def rec(col):
        col = refine(A, col)
        if len(set(col)) == n:
            pos = col
            code = tuple(sorted((min(pos[u], pos[v]), max(pos[u], pos[v])) for u in range(n) for v in range(u+1, n) if A[u] >> v & 1))
            if best[0] is None or code < best[0]: best[0] = code
            return
        # first smallest non-singleton cell
        cnt = {}
        for c in col: cnt[c] = cnt.get(c, 0) + 1
        cell = min((c for c in cnt if cnt[c] > 1), key=lambda c: (cnt[c], c))
        for v in range(n):
            if col[v] == cell:
                nc = [2 * c for c in col]; nc[v] = 2 * cell - 1
                rec(nc)
    rec([0] * n)
    return (n, best[0])
