"""Exact census of the project's lists of twin-free maximal triangle-free graphs (n <= 17).
For every graph: exact verdict (above / boundary / nofull_eq / below) with integer certificates,
and for every graph in normal form an explicit recognition into the families of Theorem A (Appendix C, "Census";
a test, not used in any proof).
LISTDIR must contain files twinfree_h{n}.g6 (graph6, one graph per line) with all twin-free MTF graphs on n vertices.
These input lists are NOT included in the repository; the committed outputs out/census.log and
out/census_normalform.json (the 50 graphs in normal form, read by several scripts in ../problem4) were produced with
them.  Running this script overwrites out/census_normalform.json.
usage: python3 census.py LISTDIR NMAX > out/census.log      (NMAX = 17 for the committed log)"""
import sys, json, time
from lib import *
from families import *

LISTDIR, NMAX = sys.argv[1], int(sys.argv[2])

def recognise(H):
    n = len(H); labels = []
    if n % 3 == 2 and is_iso(H, word_graph(n)):
        labels.append('A:Gamma_%d' % ((n + 1) // 3))
    for i in range(2, 8):
        for mu in (0, 1):
            for nu in (0, 1):
                if 3 * i + 7 - mu - nu == n and is_iso(H, vega(i, mu, nu)):
                    labels.append('V:Upsilon_%d^%d%d' % (i, mu, nu))
    if any(frame_is_strict(H, h) for h in hexagon_frames(H)):
        labels.append('T:strict tower')
    for nm, s in SPORADIC.items():
        if is_iso(H, g6_decode(s)): labels.append('S:' + nm)
    for wd, off in (('0120', 10), ('01201', 11)):
        if (n - off) % 3 == 0 and n > off and is_iso(H, F((n - off) // 3, wd)[0]):
            labels.append('F:F_%d(%s)' % ((n - off) // 3, wd))
    if is_iso(H, g6_decode(X16)): labels.append('X:X16')
    # Upsilon_2^10 and Upsilon_2^01 are isomorphic: merge duplicate labels of the same family letter V
    fam = sorted(set(l[0] for l in labels))
    return labels, fam

tot = {}
rows = []
t0 = time.time()
problems = []
for n in range(2, NMAX + 1):
    try:
        lines = [l.strip() for l in open('%s/twinfree_h%d.g6' % (LISTDIR, n)) if l.strip()]
    except FileNotFoundError:
        lines = []
    cnt = dict(total=0, above=0, boundary=0, nofull_eq=0, below=0)
    famcnt = {}; chicnt = {}
    for s in lines:
        H = g6_decode(s)
        assert len(H) == n and maximal_tf(H) and twin_free(H), s
        cnt['total'] += 1
        v = classify_weights(H)
        cnt[v[0]] += 1
        if v[0] in ('above', 'boundary'):
            labels, fam = recognise(H)
            chi = chromatic_number(H)
            key = (v[0], chi); chicnt[key] = chicnt.get(key, 0) + 1
            ok = len(fam) == 1
            # consistency with Theorem A
            if ok:
                f = fam[0]
                if f in 'AV' and v[0] != 'above': ok = False
                if f in 'TSFX' and v[0] != 'boundary': ok = False
                if f == 'A' and chi > 3: ok = False
                if f == 'T' and chi != 3: ok = False
                if f in 'VSFX' and chi != 4: ok = False
            if not ok: problems.append((s, v[0], labels, chi))
            for f in fam: famcnt[(v[0], f)] = famcnt.get((v[0], f), 0) + 1
            rows.append(dict(g6=s, n=n, verdict=v[0], chi=chi, labels=labels, w=v[1], c=(v[2] if v[0] == 'boundary' else None),
                             nhexframes=len(hexagon_frames(H)), degs=sorted(len(a) for a in H)))
            print('  NF', s, v[0], 'chi=%d' % chi, labels, 'w=', v[1], flush=True)
    tot[n] = cnt
    print('n=%d' % n, cnt, 'families', {k[0] + '/' + k[1]: c for k, c in sorted(famcnt.items())}, 'chi', {k[0] + '/chi%d' % k[1]: c for k, c in sorted(chicnt.items())}, 'time %.0fs' % (time.time() - t0), flush=True)
json.dump(rows, open('out/census_normalform.json', 'w'), indent=0)
print('TOTAL graphs', sum(c['total'] for c in tot.values()))
print('normal form', len(rows), 'boundary', sum(1 for r in rows if r['verdict'] == 'boundary'))
print('PROBLEMS (graphs fitting no family / several families / inconsistent):', problems)
