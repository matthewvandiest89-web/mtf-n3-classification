"""Finite checks behind Section 6 of the paper (frames of order four; Theorem 6.7), computations C1 and C5 of
Section 10 / Appendix C.  Own code.
 (a) the 4-regular triangle-free graphs on 12 vertices: own generator, 12 isomorphism classes;
 (b) for each of the 94 'variants' (pattern + set of merged twin pairs): types, dead types, splits, verdict;
 (c) hosts of a Chvatal frame: the 256 graphs D(P), exact decision, identification.
usage: python3 order4.py > out/order4.log"""
from itertools import combinations, product
from lib import *
from families import *

PAT_TXT = """
R0  0:1234 1:0567 2:089a 3:056b 4:0568 5:1349 6:134a 7:189a 8:247b 9:257b a:267b b:389a
R1  0:1234 1:0567 2:089a 3:056b 4:0578 5:1349 6:138a 7:149a 8:246b 9:257b a:267b b:389a
R2  0:1234 1:0567 2:089a 3:056b 4:0789 5:138a 6:139a 7:14ab 8:245b 9:246b a:2567 b:3789
R3  0:1234 1:0567 2:089a 3:056b 4:078b 5:1389 6:138a 7:149a 8:2456 9:257b a:267b b:349a
R4  0:1234 1:0567 2:089a 3:058b 4:0569 5:134a 6:148b 7:189a 8:2367 9:247b a:257b b:369a
R5  0:1234 1:0567 2:089a 3:058b 4:069b 5:139a 6:148a 7:189b 8:2367 9:2457 a:256b b:347a
R6  0:1234 1:0567 2:089a 3:0567 4:0589 5:134b 6:138a 7:139a 8:246b 9:247b a:267b b:589a
R7  0:1234 1:0567 2:089a 3:0567 4:089a 5:138b 6:138b 7:139a 8:2456 9:247b a:247b b:569a
R8  0:1234 1:0567 2:0589 3:0567 4:0589 5:1234 6:13ab 7:13ab 8:24ab 9:24ab a:6789 b:6789
R9  0:1234 1:0567 2:0589 3:0567 4:0689 5:123a 6:134b 7:13ab 8:24ab 9:24ab a:5789 b:6789
R10 0:1234 1:0567 2:0589 3:0568 4:0679 5:123a 6:134b 7:14ab 8:23ab 9:24ab a:5789 b:6789
R11 0:1234 1:0567 2:0589 3:0678 4:0679 5:12ab 6:134a 7:134b 8:23ab 9:24ab a:5689 b:5789
"""
def parse():
    P = {}
    for line in PAT_TXT.strip().splitlines():
        t = line.split(); adj = [set() for _ in range(12)]
        for item in t[1:]:
            v, ns = item.split(':'); v = int(v, 16)
            for ch in ns: adj[v].add(int(ch, 16))
        assert all(len(a) == 4 for a in adj) and all(v in adj[u] for v in range(12) for u in adj[v]) and triangle_free(adj)
        P[t[0]] = adj
    return P
PATTERNS = parse()

# ------------------------------------------------------------------ (a) generator
def gen_quartic_tf_12():
    n = 12; found = {}
    adj = [set() for _ in range(n)]
    def add(u, v): adj[u].add(v); adj[v].add(u)
    def rem(u, v): adj[u].discard(v); adj[v].discard(u)
    for v in (1, 2, 3, 4): add(0, v)          # wlog N(0) = {1,2,3,4}
    for v in (5, 6, 7): add(1, v)             # wlog N(1) = {0,5,6,7}  (1 has no neighbour in {2,3,4})
    count = [0]
    def rec(v):
        while v < n and len(adj[v]) == 4: v += 1
        if v == n:
            count[0] += 1
            key = invariant(adj)
            lst = found.setdefault(key, [])
            cur = [set(a) for a in adj]
            if not any(is_iso(cur, g) for g in lst): lst.append(cur)
            return
        need = 4 - len(adj[v])
        cand = [u for u in range(v + 1, n) if len(adj[u]) < 4 and u not in adj[v] and not (adj[u] & adj[v])]
        for S in combinations(cand, need):
            # S must be independent w.r.t. current edges, and adding all must keep triangle-freeness
            if any(b in adj[a] for a, b in combinations(S, 2)): continue
            ok = True
            for u in S:
                if adj[u] & adj[v]: ok = False; break
                add(v, u)
            if ok:
                # the new neighbours share the neighbour v, so they must stay non-adjacent: guaranteed later by the
                # common-neighbour test (adj[u] & adj[v'] non-empty blocks the edge)
                if all(len(adj[t]) + (n - v - 2) >= 4 for t in range(v + 1, n)):
                    rec(v + 1)
            for u in S:
                if v in adj[u]: rem(v, u)
    rec(2)
    return [g for lst in found.values() for g in lst], count[0]

# ------------------------------------------------------------------ (b) variants and types
class Variant:
    def __init__(self, name, R, merged):
        self.name = name; self.R = R; self.merged = merged     # merged: list of twin pairs (u,u') identified (rep = u)
        drop = {b for a, b in merged}
        self.F = [v for v in range(12) if v not in drop]
        self.c = {v: (2 if any(a == v for a, b in merged) else 1) for v in self.F}
        self.adj = {v: {u for u in R[v] if u in self.c} for v in self.F}
        tw = [(u, v) for u in range(12) for v in range(u + 1, 12) if R[u] == R[v]]
        self.split = [p for p in tw if p not in merged]
        assert sum(self.c.values()) == 12
        assert all(sum(self.c[u] for u in self.adj[v]) == 4 for v in self.F)
    def indep(self, S):
        return all(b not in self.adj[a] for a, b in combinations(S, 2))
    def weight(self, S): return sum(self.c[v] for v in S)
    def types(self):
        out = []
        for k in range(2, 5):
            for S in combinations(self.F, k):
                if self.weight(S) == 4 and self.indep(S): out.append(frozenset(S))
        return out
    def live(self, types):
        """greatest subfamily closed under: T in L, r in F\\T with T & N(r) = {}  =>  F \\ (T | N(r)) in L"""
        L = set(types); Fs = set(self.F)
        changed = True
        while changed:
            changed = False
            for T in list(L):
                for r in self.F:
                    if r in T or (T & self.adj[r]): continue
                    if frozenset(Fs - T - self.adj[r]) not in L:
                        L.discard(T); changed = True; break
        return L
    def hexagons(self):
        out = []
        for S in combinations(self.F, 6):
            S = set(S)
            if all(len(self.adj[v] & S) == 2 for v in S):
                # connected?
                seen = {next(iter(S))}; st = list(seen)
                while st:
                    x = st.pop()
                    for y in self.adj[x] & S:
                        if y not in seen: seen.add(y); st.append(y)
                if len(seen) == 6: out.append(frozenset(S))
        return out
    def splits(self):
        hx = self.hexagons(); out = []
        for i, h in enumerate(hx):
            for h2 in hx[i:]:
                if all((v in h) + (v in h2) == self.c[v] for v in self.F): out.append((h, h2))
        return out
    def c_obstruction(self):
        Fs = set(self.F)
        for r, r2 in combinations(self.F, 2):
            if r2 in self.adj[r] or (self.adj[r] & self.adj[r2]): continue
            rest = Fs - self.adj[r] - self.adj[r2]
            if not self.indep(rest): return (r, r2, sorted(rest))
        return None
    def modes(self, pair):
        u, u2 = pair
        S0 = self.adj[u]; assert S0 == self.adj[u2]
        G = [v for v in self.F if v not in S0 and v not in pair]
        assert self.weight(G) == 6
        out = []
        for k in range(1, len(G)):
            for X in combinations(G, k):
                if self.weight(X) == 3 and self.indep(X) and self.indep([v for v in G if v not in X]):
                    out.append(frozenset(X))
        return G, out

def all_variants():
    out = []
    for name, R in PATTERNS.items():
        tw = [(u, v) for u in range(12) for v in range(u + 1, 12) if R[u] == R[v]]
        # twin classes have size <= 2
        assert all(sum(1 for p in tw if v in p) <= 1 for v in range(12)), name
        for k in range(len(tw) + 1):
            for merged in combinations(tw, k):
                out.append(Variant(name, R, list(merged)))
    return out

def main():
    print('(a) generator of 4-regular triangle-free graphs on 12 vertices')
    gens, cnt = gen_quartic_tf_12()
    print('   labelled outputs %d, isomorphism classes %d' % (cnt, len(gens)))
    match = {}
    for name, R in PATTERNS.items():
        js = [j for j, g in enumerate(gens) if is_iso(g, R)]
        assert len(js) == 1; match[name] = js[0]
        tw = [(u, v) for u in range(12) for v in range(u + 1, 12) if R[u] == R[v]]
        print('   %-3s g6=%s  alpha-check twins=%s chi=%d MTF=%s' % (name, g6_encode(R), tw, chromatic_number(R), maximal_tf(R)))
    assert len(set(match.values())) == 12 == len(gens)
    print('   the 12 classes are exactly R0..R11: OK')
    import networkx as nx
    ch = nx.chvatal_graph(); ch = [set(ch[v]) for v in range(12)]
    assert is_iso(ch, PATTERNS['R4']); print('   R4 is the Chvatal graph: OK')
    assert is_iso(PATTERNS['R8'], blowup(from_edges(6, [(i, (i + 1) % 6) for i in range(6)]), [2] * 6)); print('   R8 = C6[2]: OK')

    print('(b) the variants')
    V = all_variants(); print('   number of variants:', len(V))
    assert len(V) == 94
    verdict_count = {}
    for var in V:
        types = var.types(); live = var.live(types); splits = var.splits()
        tag = None; info = ''
        ob = var.c_obstruction()
        if ob:
            tag = 'C-obstruction'; info = 'r=%d r\'=%d rest=%s' % ob
        elif var.name == 'R4':
            tag = 'R4 (Chvatal frame): see (c)'
        else:
            # split pairs without any candidate mode => the two F-twins are twins of H
            nomode = [p for p in var.split if not var.modes(p)[1]]
            if nomode:
                tag = 'twins'; info = 'split pair %s admits no separator type' % (nomode[0],)
            elif not var.split:
                good = [(h, h2) for h, h2 in splits if all(len(T & h) == 2 for T in live)]
                if good:
                    tag = 'hexagon frame forced'; info = 'h=%s h\'=%s (types %d, live %d)' % (sorted(good[0][0]), sorted(good[0][1]), len(types), len(live))
            else:
                # one mode per split pair
                allok = True; ncase = 0
                modelists = [var.modes(p) for p in var.split]
                for choice in product(*[m[1] for m in modelists]):
                    ncase += 1
                    allowed = set(types)
                    for (u, u2), (G, _), X in zip(var.split, modelists, choice):
                        keep = {frozenset({u}) | X, frozenset({u2}) | (frozenset(G) - X)}
                        for T in list(allowed):
                            if ((u in T) != (u2 in T)) and T not in keep: allowed.discard(T)
                    L = var.live(allowed)
                    if not any(all(len(T & h) == 2 for T in L) for h, h2 in splits):
                        allok = False
                if allok:
                    tag = 'one mode per split pair => hexagon frame forced'; info = '%d mode assignments, modes per pair %s' % (ncase, [len(m[1]) for m in modelists])
        assert tag is not None, (var.name, var.merged)
        verdict_count[(var.name, tag)] = verdict_count.get((var.name, tag), 0) + 1
        print('   %-3s merged=%-34s types=%2d live=%2d splits=%2d : %s  %s' % (var.name, var.merged, len(types), len(live), len(splits), tag, info))
    print('   summary:')
    for k, v in sorted(verdict_count.items()): print('     ', k, v)
    tot_modes = 0
    for var in V:
        if var.name in ('R6', 'R7') and var.split:
            p = 1
            for q in var.split: p *= len(var.modes(q)[1])
            tot_modes += p
    print('   total number of mode assignments over split variants of R6, R7:', tot_modes)
    # R8 fully merged
    var = [v for v in V if v.name == 'R8' and len(v.merged) == 6][0]
    assert len(var.F) == 6 and all(len(var.adj[v]) == 2 for v in var.F) and all(var.c[v] == 2 for v in var.F)
    print('   R8, all pairs merged: F is a hexagon with c = 2 on it (frame = twice a hexagon frame): OK')

    print('(c) hosts of a Chvatal frame')
    R = PATTERNS['R4']; var = [v for v in V if v.name == 'R4'][0]
    types = var.types(); clone = [frozenset(R[v]) for v in range(12)]
    port = [T for T in types if T not in clone]
    print('   types %d, clone types %d, port types %d: %s' % (len(types), len(set(clone)), len(port), [sorted(T) for T in port]))
    assert len(types) == 20 and len(port) == 8
    # no three pairwise disjoint types (chi(R4) = 4)
    assert not any(not (A & B) and not (A & C) and not (B & C) for A, B, C in combinations(types, 3))
    assert chromatic_number(R) == 4
    print('   no partition of F into three types (chi = 4): OK')
    # consistency: r in T  <=>  T disjoint from N(r)
    assert all((r in T) == (not (T & R[r])) for T in types for r in range(12))
    classes = []
    for mask in range(256):
        P = [port[i] for i in range(8) if mask >> i & 1]
        n = 12 + len(P); T = [frozenset(R[v]) for v in range(12)] + P
        H = from_edges(n, [(i, j) for i in range(n) for j in range(i + 1, n) if not (T[i] & T[j])])
        assert induced(H, range(12)) == R
        assert all(H[y] & set(range(12)) == set(T[y]) for y in range(n))
        assert maximal_tf(H) and twin_free(H)
        key = invariant(H)
        for cl in classes:
            if cl[0] == key and is_iso(cl[1], H): cl[2] += 1; break
        else: classes.append([key, H, 1])
    print('   256 graphs D(P), all twin-free MTF; isomorphism classes:', len(classes))
    nf = 0
    for key, H, mult in classes:
        v = classify_weights(H)
        if v[0] in ('above', 'boundary'):
            nf += 1
            names = [nm for nm, s in list(SPORADIC.items()) + [('X16', X16)] if is_iso(H, g6_decode(s))]
            hf = hexagon_frames(H)
            print('   normal form: n=%d (x%d) %s %s w=%s  hexagon frames %d  -> %s' % (len(H), mult, g6_encode(H), v[0], v[1], len(hf), names))
            assert len(names) == 1 and v[0] == 'boundary'
        else:
            assert v[0] in ('nofull_eq', 'below')
    print('   classes in normal form: %d (the other %d have an integer near-frame with a deficient vertex or t*<1/3)' % (nf, len(classes) - nf))
    print('ALL CHECKS PASSED')

if __name__ == '__main__':
    main()
