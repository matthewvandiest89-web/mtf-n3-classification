"""Finite checks behind the hexagon-frame part of the proof (Section 5 of the paper; computations C2, C3, C4, C6 of
Section 10 / Appendix C).  Own code.
 (1) C2: one fat position with staircase size 1 (Proposition 5.14 (b)): the 69 candidates (15 words x label sets),
     exact decision;
 (2) C3: two fat positions, sizes (1,1), word s f f' s (Proposition 5.12): the graph L6;
 (3) C4: the families F_r(word): twin-free MTF, frames, chi, explicit full-support points, 4-colouring (r <= RMAX);
 (4) C6: the sporadic graphs and X16: exact description of P_H (dimension, vertices), slack vertices.
usage: python3 hexchecks.py RMAX > out/hexchecks.log"""
import sys
from itertools import combinations, product
from lib import *
from families import *
RMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
NAMED = dict(SPORADIC); NAMED['X16'] = X16
NAMED['F_1(120)=KsaAb@wJ_y?{'] = 'KsaAb@wJ_y?{'

print('(1) one fat position, staircase size 1')
words = []
for L in range(3, 9):
    for s in range(3):
        w = [(s + i) % 3 for i in range(L)]
        if set(w) == {0, 1, 2} and w.count(2) <= 2: words.append(w)
print('   words:', [''.join(map(str, w)) for w in words], len(words))
assert len(words) == 15
labelsets = [[0], [1], [0, 1]]
ncand = 0; feasible = {}
for w in words:
    k2 = w.count(2)
    for ls in product(labelsets, repeat=k2):
        if set(sum(ls, [])) != {0, 1}: continue
        ncand += 1
        it = iter(ls); groups = []
        for ch in w:
            groups.append((3, next(it)) if ch == 2 else (ch + 1, [0]))
        H, names = fat_word_graph((0, 0, 1), groups)
        desc = ''.join(map(str, w)) + ' ' + str([l for l in ls])
        if not triangle_free(H): print('   %-28s not triangle-free' % desc); continue
        if not maximal_tf(H): print('   %-28s not maximal' % desc); continue
        if not twin_free(H): print('   %-28s has twins' % desc); continue
        v = classify_weights(H)
        if v[0] in ('below', 'nofull_eq'):
            c = v[-1]; d = [names[i] for i in range(len(H)) if M_times(H, c)[i] < 0]
            print('   %-28s n=%d excluded: near-frame of order %s, deficient %s' % (desc, len(H), Fr(sum(c), 3), d[:3])); continue
        nm = [k for k, s in NAMED.items() if is_iso(H, g6_decode(s))] + [('F_1(%s)' % wd) for wd in ('0120', '01201') if is_iso(H, F(1, wd)[0])]
        print('   %-28s n=%d NORMAL FORM (%s) chi=%d w=%s -> %s' % (desc, len(H), v[0], chromatic_number(H), v[1], nm))
        assert len(nm) == 1 and v[0] == 'boundary'
        feasible.setdefault(nm[0], []).append(desc)
print('   candidates: %d ; in normal form: %d ; graphs: %d' % (ncand, sum(map(len, feasible.values())), len(feasible)))
for k, v in feasible.items(): print('     ', k, v)
assert ncand == 69

print('(2) two fat positions of size 1, word  s f f\' s')
H, names = fat_word_graph((0, 1, 1), [(1, [0]), (2, [0, 1]), (3, [0, 1]), (1, [0])])
v = classify_weights(H)
print('   n=%d MTF=%s twinfree=%s verdict=%s chi=%d iso L6=%s w=%s' % (len(H), maximal_tf(H), twin_free(H), v[0], chromatic_number(H), is_iso(H, g6_decode(SPORADIC['L6'])), dict(zip(names, v[1]))))
assert is_iso(H, g6_decode(SPORADIC['L6'])) and v[0] == 'boundary'

print('(3) families, r = 1..%d' % RMAX)
def pt(r, wd, names):
    w = {}
    if wd == '120':
        for nm in names: w[nm] = 1 if nm[0] in 'au' else 2
    elif wd == '0120':
        base = dict(a1=r + 1, u1=r + 1, a2=r, u2=r, a3=1, u3=1)
        ports = [nm for nm in names if nm.startswith('z')]
        for nm in names:
            if nm in base: w[nm] = base[nm]
            elif nm[0] in 'vx': w[nm] = 1
        # word 0 1 2 0 : groups g0 (class 1) = c1, g1 (class 2) = d, g2 = z's, g3 (class 1) = c2
        for nm in ports:
            g = int(nm.split('_g')[1].split('_')[0])
            w[nm] = {0: 1, 1: r, 2: 1, 3: r}[g]
    elif wd == '01201':
        base = dict(a1=2 * (r + 1), u1=2 * (r + 1), a2=2 * (r + 1), u2=2 * (r + 1), a3=2, u3=2)
        for nm in names:
            if nm in base: w[nm] = base[nm]
            elif nm[0] in 'vx': w[nm] = 2
            elif nm.startswith('z'):
                g = int(nm.split('_g')[1].split('_')[0])
                # groups: g0 = c1 (class 1), g1 = d1 (class 2), g2 = z's, g3 = c2 (class 1), g4 = d2 (class 2)
                w[nm] = {0: 1, 1: 2 * r + 1, 2: 2, 3: 2 * r + 1, 4: 1}[g]
    return [w[nm] for nm in names]
for r in range(1, RMAX + 1):
    for wd in ('120', '0120', '1201', '01201'):
        H, names = F(r, wd)
        assert maximal_tf(H) and twin_free(H)
        hf = hexagon_frames(H)
        q = tuple(names.index(x) for x in ('a1', 'u3', 'a2', 'u1', 'a3', 'u2'))
        assert any(set(h) == set(q) for h in hf)
        chi = chromatic_number(H)
        if wd == '1201':
            assert is_iso(H, F(r, '0120')[0]); continue
        w = pt(r, wd, names)
        assert check_full_support_point(H, w), (r, wd)
        slack = [names[i] for i, m in enumerate(M_times(H, w)) if m > 0]
        strict = [frame_is_strict(H, h) for h in hf]
        if wd == '120':
            assert chi == 3 and any(strict)
        else:
            assert chi == 4 and not any(strict) and len(hf) == 1
            # explicit 4-colouring (position 3 fat):  (A \ a1) u P1 | (U \ u2) u P2 | P3 u {a1} | {u2}
            col = {}
            for nm in names:
                if nm == 'a1': col[nm] = 2
                elif nm == 'u2': col[nm] = 3
                elif nm[0] in 'av': col[nm] = 0
                elif nm[0] in 'ux': col[nm] = 1
                else: col[nm] = {'1': 0, '2': 1, '3': 2}[nm[1]]
            assert all(col[names[a]] != col[names[b]] for a, b in edges_of(H))
            # F_1(word) induced
            if r > 1:
                keep = [i for i, nm in enumerate(names) if not (nm[0] in 'vx' and nm not in ('v3_%d' % r, 'x3_1')) and not (nm.startswith('z3') and nm.split('_l')[1] not in ('0', str(r)))]
                assert is_iso(induced(H, keep), F(1, wd)[0])
        print('   F_%d(%s): n=%d frames=%d strict=%s chi=%d explicit point OK (sum %d), slack at %s' % (r, wd, len(H), len(hf), strict, chi, sum(w), slack))

print('(4) P_H of the sporadic graphs and X16 (exact)')
def nullspace(rows, ncol):
    """rational solution set of rows . x = rhs given as augmented rows; returns (particular, basis)"""
    M = [[Fr(a) for a in r] for r in rows]; piv = []; r = 0
    for c in range(ncol):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; f = M[r][c]; M[r] = [a / f for a in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                g = M[i][c]; M[i] = [a - g * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    assert all(M[i][ncol] == 0 for i in range(r, len(M)))
    free = [c for c in range(ncol) if c not in piv]
    part = [Fr(0)] * ncol
    for i, c in enumerate(piv): part[c] = M[i][ncol]
    basis = []
    for f in free:
        v = [Fr(0)] * ncol; v[f] = Fr(1)
        for i, c in enumerate(piv): v[c] = -M[i][f]
        basis.append(v)
    return part, basis
def solve_small(Amat, b):
    n = len(Amat); M = [[Fr(x) for x in Amat[i]] + [Fr(b[i])] for i in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None: return None
        M[c], M[p] = M[p], M[c]; f = M[c][c]; M[c] = [a / f for a in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                g = M[i][c]; M[i] = [a - g * bb for a, bb in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]
def PH_vertices(H):
    n = len(H)
    # forced equalities: vertices v with d_w(v) = 1/3 on all of P_H  <=> v in the support of some rational near-frame;
    # decide by exact LP-free reasoning: v is forced iff there is no w in P_H with slack at v; use find via LP + exact check
    import numpy as np
    from scipy.optimize import linprog
    forced = []
    A = np.zeros((n, n))
    for v in range(n):
        for u in H[v]: A[v, u] = 1
    M = 3 * A - 1
    slackpts = {}
    for v in range(n):
        r = linprog(-M[v], A_ub=-M, b_ub=np.zeros(n), A_eq=np.ones((1, n)), b_eq=[1.0], bounds=[(0, None)] * n, method='highs')
        ok = False
        if r.status == 0 and -r.fun > 1e-9:
            for md in (12, 60, 360, 2520, 10**5):
                w = to_int_vector(_r(r.x, md))
                Mw = M_times(H, w)
                if all(a >= 0 for a in w) and all(m >= 0 for m in Mw) and Mw[v] > 0: ok = True; slackpts[v] = w; break
        if not ok: forced.append(v)
    # certificate that the 'forced' vertices are forced: a near-frame c (3Ac <= sum c) with supp c containing them
    return forced, slackpts
def _r(x, md): return [Fr(float(a)).limit_denominator(md) if a > 1e-11 else Fr(0) for a in x]
for nm, s in list(SPORADIC.items()) + [('X16', X16)]:
    H = g6_decode(s); n = len(H)
    forced, slackpts = PH_vertices(H)
    # exact certificate for forced vertices: sum of hexagon frames and (for Chvatal-frame graphs) order-4 frames
    cover = set()
    for h in hexagon_frames(H): cover |= set(h)
    # order-4 frames with c = 1 on an induced Chvatal graph
    R4 = chvatal()
    cov4 = set()
    if not set(range(n)) <= cover:
        for S in combinations(range(n), 12):
            if all(len(H[y] & set(S)) == 4 for y in range(n)): cov4 |= set(S)
    assert set(forced) <= cover | cov4, (nm, forced, cover, cov4)
    assert all(v not in cover | cov4 for v in slackpts)
    # affine hull: w with (3A-J)w = 0 on forced rows ; normalise sum = 1
    rows = [[(3 if u in H[v] else 0) - 1 for u in range(n)] + [0] for v in forced] + [[1] * n + [1]]
    part, basis = nullspace(rows, n)
    d = len(basis)
    # inequalities in parameter space: w_i >= 0 (all i), (Mw)_v >= 0 (v not forced)
    ineq = []
    for i in range(n): ineq.append(([b[i] for b in basis], part[i]))
    for v in range(n):
        if v in forced: continue
        row = [(3 if u in H[v] else 0) - 1 for u in range(n)]
        ineq.append(([sum(row[u] * b[u] for u in range(n)) for b in basis], sum(row[u] * part[u] for u in range(n))))
    verts = set()
    for comb in combinations(range(len(ineq)), d):
        sol = solve_small([ineq[i][0] for i in comb], [-ineq[i][1] for i in comb]) if d else []
        if sol is None: continue
        if all(sum(a * t for a, t in zip(co, sol)) + cst >= 0 for co, cst in ineq):
            w = tuple(part[i] + sum(t * b[i] for t, b in zip(sol, basis)) for i in range(n))
            verts.add(w)
    print('   %-13s n=%d  dim P_H = %d, vertices of P_H: %d, vertices with slack possible: %s' % (nm, n, d, len(verts), sorted(slackpts)))
    for w in sorted(verts):
        iv = to_int_vector(list(w)); print('        vertex (x1/%d): %s' % (sum(iv), iv))
    bary = [sum(w[i] for w in verts) / len(verts) for i in range(n)]
    ib = to_int_vector(bary)
    print('        barycentre (x1/%d): %s  full support: %s, in P_H: %s' % (sum(ib), ib, all(a > 0 for a in ib), all(m >= 0 for m in M_times(H, ib))))
print('ALL CHECKS PASSED')
