import json, sys
p = int(sys.argv[1]); A = json.load(open('fpa_%d.json' % p))
rs = A['recipes']
def f(x): return '%.3f' % x if isinstance(x, float) else str(x)
print('recipe freq metric | row sector parity | d(+1) d(-1) d_best (sigma*) | dual off | dual/dir | inertia best | d arch | d -comb')
for r in rs:
    if 'note' in r: print(r['recipe'], r['freq'], r['metric'], r['row'], r['sector'], r['parity'], 'ZERO'); continue
    if r['recipe'] == 'R_l':
        print('R_l', r['freq'], r['metric'], '|', r['row'], r['sector'], r['parity'], '| d', f(r['d_best']), 'c', f(r['c']), 'rank', r['rank_G'], 'M', r['M'], 'orbit pen inertia', r['orbit_pen_inertia']); continue
    print(r['recipe'], r['freq'], r['metric'], '|', r['row'], r['sector'], r['parity'], '|', f(r['d_sig_p1']), f(r['d_sig_m1']), f(r['d_best']), '(%.2g)' % r['sigma_best'], '|', f(r['d_dual_off']), '|', '%.3g' % r['dual_over_dir'], '|', r['inertia_best'], '|', f(r.get('d_arch108_best', '')), f(r.get('d_mcomb_best', '')))
