"""tabulate (registered criteria C1-C4: compute/receipts/2026-11-03_jitterbug_heegner/proposal.md).  Usage: python3 tabulate.py <receipt dir>  > tables.md"""
import sys, json, glob, math
import numpy as np
R = sys.argv[1]
HEEG = (1, 2, 3, 5, 11, 17, 41)
FLOOR, NEG = -1e-7, -1e-4
def load(d):
    out = {}
    for f in glob.glob(f'{R}/{d}/c*_a*.json'):
        j = json.load(open(f))
        out[(round(j['c'], 3), j['a'])] = [r['lambda_'][0] for r in j['runs']]
    return out
S, B, O = load('data'), load('data_band'), load('data_onset')
ALL = {}
for dct in (S, B, O): ALL.update(dct)
def isH(c): return any(abs(c - h) < 1e-9 for h in HEEG)
def fmt(l): return f'{l[0]:+.2e} / {l[1]:+.2e}'
def neg(l, thr=NEG): return l[0] < thr and l[1] < thr
cs_S = sorted({k[0] for k in S}); A_S = (1, 1.5, 2, 2.5)

# ---- Tier S
print('## Tier S: lambda_min(c, a) at J1 / J2  (Q = x^2 + xy + c y^2, D = 1 - 4c; H = Heegner, class number one)\n')
print('| c | D | | ' + ' | '.join(f'a={a:g} (x={math.exp(2*a):.1f})' for a in A_S) + ' |')
print('|---|---|---|' + '---|' * len(A_S))
for c in cs_S:
    print(f'| {c:.2f} | {1-4*c:.2f} | {"H" if isH(c) else ""} | ' + ' | '.join(fmt(S[(c, a)]) for a in A_S) + ' |')
ctrl = {a: [min(S[(float(h), a)][i] for h in HEEG) for i in (0, 1)] for a in A_S}
print('\nMost negative Heegner control per (a, J): ' + '; '.join(f'a={a:g}: {ctrl[a][0]:+.2e} / {ctrl[a][1]:+.2e}' for a in A_S))
G = [c for c in cs_S if not isH(c)]
print(f'\nGeneric set G ({len(G)} points): {G}')
# C1
c1 = all(S[(float(h), a)][i] >= FLOOR for h in HEEG for a in (1, 1.5, 2) for i in (0, 1))
worst = min(S[(float(h), a)][i] for h in HEEG for a in (1, 1.5, 2) for i in (0, 1))
print(f'\nC1 (Heegner, a<=2, both J >= -1e-7): {"HOLDS" if c1 else "FAILS"}; most negative value over the 7 Heegner c, a in {{1,1.5,2}}: {worst:+.2e}')
print('Heegner at a=2.5 (reported): ' + ', '.join(f'c={h}: {S[(float(h),2.5)][0]:+.1e}/{S[(float(h),2.5)][1]:+.1e}' for h in HEEG))
# C2
def clear(c, a):
    l = S[(c, a)]
    thr = NEG if a < 2.5 else min(NEG, 100 * min(ctrl[a]))
    return l[0] < thr and l[1] < thr
print('\nGeneric c clearly negative (< -1e-4 both J; a=2.5: also < 100 x most negative Heegner control = %.1e):' % min(NEG, 100*min(ctrl[2.5])))
for a in A_S:
    n = [c for c in G if clear(c, a)]
    print(f'- a={a:g}: {len(n)}/{len(G)}' + (f'  ({n})' if len(n) < len(G) else ''))
anyneg = [c for c in G if any(clear(c, a) for a in A_S)]
print(f'- clearly negative at some a<=2.5: {len(anyneg)}/{len(G)}; never clearly negative: {[c for c in G if c not in anyneg]}')
print(f'- lambda_min < -0.1 at both J at a=2.5: {sum(1 for c in G if S[(c,2.5)][0] < -0.1 and S[(c,2.5)][1] < -0.1)}/{len(G)}')
inter = [(c, a) for c in G for a in A_S if not clear(c, a) and min(S[(c, a)]) < FLOOR]
print(f'- intermediate values (between -1e-4 and -1e-7, or failing only the 100x rule), (c,a): {inter}')
verdict = 'MIXED'
if c1 and len(anyneg) >= 2: verdict = 'POS'
elif c1 and all(min(S[(c, a)]) >= FLOOR for c in G for a in A_S): verdict = 'NEG'
print(f'\nVERDICT (C1, C2): {verdict}')

# ---- C3 onset
print('\n## Tier O: lambda_min(a) at generic c (onset of negativity; x = e^{2a})\n')
AO = [0.75 + 0.25 * i for i in range(11)]
print('| c | ' + ' | '.join(f'a={a:g}' for a in AO) + ' | a* | e^{2a*}/c |')
print('|---|' + '---|' * (len(AO) + 2))
onset = {}
for c in (1.5, 2.5, 4.5, 7.5, 12.5, 20.5, 33.5):
    ls = [O[(c, a)] for a in AO]
    cells = [f'{l[0]:+.1e}{"*" if neg(l) else ""}' for l in ls]
    ast = None
    for i, a in enumerate(AO):
        if all(neg(l) for l in ls[i:]): ast = a; break
    first = next((a for a, l in zip(AO, ls) if neg(l)), None)
    onset[c] = (ast, first)
    r = f'{math.exp(2*ast)/c:.1f}' if ast is not None else '-'
    print(f'| {c} | ' + ' | '.join(cells) + f' | {ast if ast is not None else "-"} | {r} |')
print('\n(* = clearly negative at both J, < -1e-4; cell shows J1 value.)  First clearly negative a (not nec. persistent): ' + str({c: v[1] for c, v in onset.items()}))
viol = []
for (c, a), l in ALL.items():
    if not isH(c) and neg(l) and math.exp(2 * a) < c: viol.append((c, a, l))
print(f'\nC3 violations (generic c, clearly negative at e^{{2a}} < c) over tiers S+B+O ({sum(1 for k in ALL if not isH(k[0]))} generic runs): {len(viol)} {viol[:10]}')
resolved = [c for c, v in onset.items() if v[0] is not None and v[0] > AO[0] and v[0] < AO[-1] or (v[0] is not None and v[0] == AO[-1])]
resolved = [c for c, v in onset.items() if v[0] is not None and v[0] > AO[0]]
print(f'Onsets resolved strictly inside the scanned range (a* > {AO[0]}): {len(resolved)}/7 {resolved}')
rat = [math.exp(2 * onset[c][0]) / c for c in resolved]
if rat: print(f'e^{{2a*}}/c over resolved c: min {min(rat):.1f}, max {max(rat):.1f}, ratio max/min {max(rat)/min(rat):.1f}')
rf = [math.exp(2 * onset[c][1]) / c for c in onset if onset[c][1] is not None]
if rf: print(f'e^{{2a_first}}/c (first clearly negative a): ' + ', '.join(f'{c}: {math.exp(2*onset[c][1])/c:.1f}' for c in onset if onset[c][1] is not None))
c3 = 'NEG' if viol else ('POS' if len(resolved) >= 4 else 'MIXED')
print(f'\nC3: {c3}')

# ---- C4 band
print('\n## Tier B: band around each Heegner c_H\n')
print('lambda_min (J1 / J2) at c = c_H +- delta; * = clearly negative (both J < -1e-4). Controls (delta=0) first.\n')
Ab = (2, 2.5, 3)
def ctl(h, a): return S[(float(h), a)] if a < 3 else B[(float(h), a)]
fits = []
rows = []
for h in HEEG:
    print(f'### c_H = {h} (D = {1-4*h})  controls: ' + '; '.join(f'a={a:g}: {ctl(h,a)[0]:+.1e}/{ctl(h,a)[1]:+.1e}' for a in Ab))
    for side in (+1, -1):
        ds = [d for d in (0.005, 0.01, 0.02, 0.04, 0.08, 0.16, 0.32, 0.64, 1.28) if h + side * d >= 1 - 1e-12]   # registered offsets
        if not ds: continue
        print(f'\nside {"+" if side>0 else "-"}:\n\n| delta | ' + ' | '.join(f'a={a:g}' for a in Ab) + ' |\n|---|' + '---|' * len(Ab))
        dstar = {}
        for d in ds:
            cells = []
            for a in Ab:
                l = B.get((round(h + side * d, 3), a))
                cells.append('-' if l is None else f'{l[0]:+.1e} / {l[1]:+.1e}{" *" if neg(l) else ""}')
            print(f'| {d:g} | ' + ' | '.join(cells) + ' |')
        for a in Ab:
            okc = min(ctl(h, a)) >= -1e-6
            fn = [d for d in ds if B.get((round(h + side * d, 3), a)) is not None and neg(B[(round(h + side * d, 3), a)])]
            if not okc: dstar[a] = ('ctrl', None)
            elif B.get((round(h + side * ds[0], 3), a)) is None: dstar[a] = ('ovf', None)
            elif not fn: dstar[a] = ('gt', ds[-1])
            elif fn[0] == ds[0]: dstar[a] = ('le', ds[0])
            else: dstar[a] = ('eq', fn[0])
        print('\ndelta* : ' + ', '.join(f'a={a:g}: ' + (f'control fails ({min(ctl(h,a)):+.1e})' if v[0]=='ctrl' else 'smallest delta overflowed (no eigenvalue)' if v[0]=='ovf' else {'eq':'','gt':'> ','le':'<= '}[v[0]] + f'{v[1]:g}') for a, v in dstar.items()))
        rows.append((h, side, dstar))
        if all(dstar[a][0] == 'eq' for a in Ab):
            x = np.array(Ab); y = np.log([dstar[a][1] for a in Ab]); beta = np.polyfit(x, y, 1)[0]
            fits.append((h, side, beta)); print(f'slope beta = d log delta*/da = {beta:+.2f}  (e^-2a law: -2);  delta* e^2a = ' + ', '.join(f'{dstar[a][1]*math.exp(2*a):.1f}' for a in Ab) + f';  delta* e^2a / c_H = ' + ', '.join(f'{dstar[a][1]*math.exp(2*a)/h:.2f}' for a in Ab))
    print()
print('Fits (c_H, side, beta): ' + str([(h, '+' if s > 0 else '-', round(b, 2)) for h, s, b in fits]))
if fits:
    med = float(np.median([b for _, _, b in fits]))
    c4 = 'POS' if len(fits) >= 4 and -3 <= med <= -1 else ('NEG' if (med > -0.5 or med < -4) and len(fits) >= 4 else 'MIXED')
    print(f'number of fits {len(fits)}; median beta {med:+.2f}; C4: {c4}')
else:
    print('no complete fits; C4: MIXED')
# partial info
print('\nCensored/partial delta* entries:')
for h, s, d in rows:
    print(f'- c_H={h} side {"+" if s>0 else "-"}: ' + ', '.join(f'a={a:g}:{v[0]}{"" if v[1] is None else ":"+str(v[1])}' for a, v in d.items()))
