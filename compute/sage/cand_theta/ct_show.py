"""cand_theta: print the numbers of data/cand_theta.json. Usage: /usr/bin/python3 ct_show.py <data_dir>"""
import json, sys, os
r = json.load(open(os.path.join(sys.argv[1], 'cand_theta.json')))
f = lambda v: float('%.4g' % v) if isinstance(v, float) else v
for x, L in r['levels'].items():
    print('=== x', x, {k: f(v) for k, v in L['harness'].items()})
    for k, v in L.items():
        if k == 'harness': continue
        if isinstance(v, list):
            print(k, [(d['e'], round(d['r'], 4), round(d['s'], 4), d['rank'], None if d['d_g1'] is None else round(d['d_g1'], 3)) for d in v]); continue
        if k == 'T3': print(k, {a: f(b) for a, b in v.items()}); continue
        print(k, {a: ([f(t) for t in b] if isinstance(b, list) else f(b)) for a, b in v.items()})
