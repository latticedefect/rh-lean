"""c1_exponent (NOT registered; post-hoc heuristic check).  Near c = 1+delta, Z/2 ~ 1 + 2 (1+delta)^{-s} + O(2^{-s}) has zeros at
Re s = sigma = ln 2 / ln(1+delta); a zero rho = sigma + i gamma contributes ~ |ghat|^2 ~ exp(2a(sigma - 1/2)) to the form.
Compares log10|lambda_min| (J2) with 2a(sigma-1/2)/ln 10.  Usage: python3 c1_exponent.py <receipt dir>"""
import sys, json, math, glob
R = sys.argv[1]
print('| delta | a | sigma = ln2/ln(1+delta) | predicted log10 | observed log10 |lambda_min| (J2) | difference |')
print('|---|---|---|---|---|---|')
for d in (0.01, 0.02, 0.04, 0.08, 0.16, 0.32):
    for a in (2, 2.5, 3):
        f = f'{R}/data_band/c{1+d:.3f}_a{a:g}.json'
        l = json.load(open(f))['runs'][1]['lambda_'][0]
        s = math.log(2) / math.log(1 + d)
        pred = 2 * a * (s - 0.5) / math.log(10)
        obs = math.log10(abs(l))
        print(f'| {d} | {a:g} | {s:.2f} | {pred:.1f} | {obs:.1f} | {obs-pred:+.1f} |')
