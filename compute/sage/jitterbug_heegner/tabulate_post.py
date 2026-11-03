"""tabulate_post (NOT registered, post-hoc).  Usage: python3 tabulate_post.py <receipt dir>"""
import sys, json, glob, math
import numpy as np
R = sys.argv[1]
NEG = -1e-4
P = {}
for f in glob.glob(f'{R}/data_post/c*_a*.json'):
    j = json.load(open(f)); P[(round(j['c'], 5), j['a'])] = [r['lambda_'][0] for r in j['runs']]
ctl = {}
for f in glob.glob(f'{R}/data/c*_a*.json') + glob.glob(f'{R}/data_band/c*_a*.json') + glob.glob(f'{R}/data_post/c*_a*.json'):
    j = json.load(open(f))
    if abs(j['c'] - round(j['c'])) < 1e-9: ctl[(round(j['c']), j['a'])] = [r['lambda_'][0] for r in j['runs']]
def neg(l): return l[0] < NEG and l[1] < NEG
print('## Post-hoc band widths (sqrt(2) ladder of delta; not registered)\n')
print('delta* = smallest ladder delta with lambda_min < -1e-4 at both J (control at delta=0 must be >= -1e-6); `<=` = already negative at the smallest ladder delta; `>` = none up to the largest.')
print('Each entry: delta*; in brackets delta* e^{2a} / c_H.\n')
res = {}
for cH, a_list, d0, kmax in ((2, (2, 2.5, 3, 3.5), 0.0005, 16), (3, (2, 2.5, 3, 3.5), 0.0005, 16), (5, (2, 2.5, 3, 3.5), 0.0005, 16), (11, (2, 2.5, 3, 3.5), 0.0005, 21), (17, (3, 3.5, 4), 0.005, 18), (41, (3, 3.5, 4), 0.005, 18)):
    for s in (1, -1):
        ds = [d0 * 2 ** (k / 2) for k in range(kmax + 1)]
        ds = [d for d in ds if cH + s * d >= 1]
        row = []
        for a in a_list:
            cl = ctl.get((cH, a))
            if cl is None: row.append((a, 'noctl', None)); continue
            if min(cl) < -1e-6: row.append((a, 'ctrlfail', None)); continue
            vals = [(d, P.get((round(cH + s * d, 5), a))) for d in ds]
            if any(v is None for _, v in vals): row.append((a, 'missing', None)); continue
            fn = [d for d, v in vals if neg(v)]
            if not fn: row.append((a, 'gt', ds[-1]))
            elif fn[0] == ds[0]: row.append((a, 'le', ds[0]))
            else: row.append((a, 'eq', fn[0]))
        res[(cH, s)] = row
        def cell(r):
            a, st, d = r
            if d is None: return f'a={a:g}: {st}'
            return f'a={a:g}: ' + {'eq': '', 'le': '<= ', 'gt': '> '}[st] + f'{d:.4g} [{d*math.exp(2*a)/cH:.2f}]'
        print(f'- c_H={cH} side {"+" if s>0 else "-"}: ' + '; '.join(cell(r) for r in row))
print('\nSlopes d log delta*/da between consecutive resolved a (e^{-2a} law: -2; grid resolution sqrt(2) gives +-0.7 per step of 0.5):\n')
sl = []
for (cH, s), row in res.items():
    pts = [(a, d) for a, st, d in row if st == 'eq']
    out = []
    for (a1, d1), (a2, d2) in zip(pts, pts[1:]):
        if abs((a2 - a1) - 0.5) < 1e-9:
            b = math.log(d2 / d1) / (a2 - a1); out.append(f'{a1:g}->{a2:g}: {b:+.2f}'); sl.append(b)
    if len(pts) >= 2:
        beta = np.polyfit([a for a, _ in pts], np.log([d for _, d in pts]), 1)[0]
        print(f'- c_H={cH} side {"+" if s>0 else "-"}: ' + ', '.join(out) + f';  LS slope over {len(pts)} resolved a: {beta:+.2f}')
if sl: print(f'\nPairwise slopes: n={len(sl)}, median {np.median(sl):+.2f}, min {min(sl):+.2f}, max {max(sl):+.2f}')
print('\n## Post-hoc onset scan at fractional c (lambda_min at J1 / J2; * = clearly negative)\n')
AO = [2.75 + 0.25 * i for i in range(8)]
print('| c | ' + ' | '.join(f'a={a:g} (x/c={math.exp(2*a)/1:.0f}/c)' for a in AO[:0]) + ' | '.join(f'a={a:g}' for a in AO) + ' | first neg a | x/c there |')
print('|---|' + '---|' * (len(AO) + 2))
for c in (25.2, 25.5, 25.8, 33.2, 33.5, 33.8, 41.2, 41.5, 41.8, 50.5, 60.5):
    ls = [P.get((c, a)) for a in AO]
    cells = ['-' if l is None else f'{l[0]:+.1e}{"*" if neg(l) else ""}' for l in ls]
    first = next((a for a, l in zip(AO, ls) if l is not None and neg(l)), None)
    print(f'| {c} | ' + ' | '.join(cells) + f' | {first if first is not None else "none <= 4.5"} | {math.exp(2*first)/c:.1f} |' if first is not None else f'| {c} | ' + ' | '.join(cells) + ' | none | - |')

print('\n## Post-hoc: lattice-value counts at the onset (nV = distinct lattice values below e^{2a}, nU = semigroup points)\n')
def nvu(c, a):
    for d in ('data', 'data_band', 'data_onset', 'data_post'):
        for f in (f'{R}/{d}/c{c:.3f}_a{a:g}.json', f'{R}/{d}/c{c:.5f}_a{a:g}.json'):
            try: j = json.load(open(f)); return j['nV'], j['nU']
            except Exception: pass
    return None
O = {}
for f in glob.glob(f'{R}/data_onset/c*_a*.json'):
    j = json.load(open(f)); O[(round(j['c'], 3), j['a'])] = [r['lambda_'][0] for r in j['runs']]
print('| c | last non-negative a (x) | first persistent-negative a (x) | nV, nU at last non-neg | nV, nU at first neg |')
print('|---|---|---|---|---|')
for c in (1.5, 2.5, 4.5, 7.5, 12.5, 20.5, 33.5):
    AOo = [0.75 + 0.25 * i for i in range(11)]
    ls = [O[(c, a)] for a in AOo]
    i0 = next((i for i in range(len(AOo)) if all(neg(l) for l in ls[i:])), None)
    if i0 is None or i0 == 0: print(f'| {c} | - | - | - | - |'); continue
    a0, a1 = AOo[i0 - 1], AOo[i0]
    print(f'| {c} | {a0:g} ({math.exp(2*a0):.0f}) | {a1:g} ({math.exp(2*a1):.0f}) | {nvu(c, a0)} | {nvu(c, a1)} |')
