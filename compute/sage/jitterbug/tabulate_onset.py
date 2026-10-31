"""tabulate_onset: lambda_min near the arithmetic points of path A (post-hoc).  Usage: python3 tabulate_onset.py <receipt dir>"""
import sys, json, glob
R = sys.argv[1]
rows = {}
for f in glob.glob(f'{R}/data_onset/c1_t*_a*.json'):
    d = json.load(open(f))
    rows[(round(d['t'], 3), d['a'])] = [r['lambda_'][0] for r in d['runs']]
for a in (2.0, 2.5, 3.0):
    d0 = json.load(open(f'{R}/data/c1_t0.00_a{a:g}.json')) if a < 3 else None
print('| t | distance to nearest arithmetic point | a=2 (J1 / J2) | a=2.5 (J1 / J2) | a=3 (J1 / J2) |')
print('|---|---|---|---|---|')
for t in sorted({k[0] for k in rows}):
    dist = min(t, 1 - t)
    cells = []
    for a in (2.0, 2.5, 3.0):
        l = rows.get((t, a))
        cells.append('-' if l is None else f'{l[0]:+.2e} / {l[1]:+.2e}')
    print(f'| {t:.3f} | {dist:.3f} | ' + ' | '.join(cells) + ' |')
