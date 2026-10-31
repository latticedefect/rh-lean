"""tabulate: lambda_min(t, a) tables from the receipt data.  Usage: python3 tabulate.py <receipt dir> <a list e.g. 1,1.5,2,2.5>"""
import sys, json, glob
R = sys.argv[1]
As = [float(x) for x in sys.argv[2].split(',')]
rows = {}
for f in glob.glob(f'{R}/data/c*_t*_a*.json'):
    d = json.load(open(f))
    rows[(int(d['c']), round(d['t'], 2), d['a'])] = d
def fmt(x): return f'{x:+.2e}'
for c, name in ((1, 'Path A  x^2 + t xy + y^2'), (2, 'Path B  x^2 + t xy + 2y^2')):
    print(f'\n### {name}: lambda_min at J1 / J2  (|U| = number of semigroup points below e^2a at the largest a)\n')
    print('| t | D | ' + ' | '.join(f'a={a:g} (J1 / J2)' for a in As) + ' |')
    print('|---|---|' + '---|' * len(As))
    ts = sorted({k[1] for k in rows if k[0] == c})
    for t in ts:
        cells = []
        for a in As:
            d = rows.get((c, t, a))
            if d is None: cells.append('-'); continue
            l = [r['lambda_'][0] for r in d['runs']]
            cells.append(f'{fmt(l[0])} / {fmt(l[1])}')
        D = rows[(c, t, As[0])]['D'] if (c, t, As[0]) in rows else float('nan')
        print(f'| {t:.2f} | {D:.4f} | ' + ' | '.join(cells) + ' |')
