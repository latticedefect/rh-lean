# lg_posthoc.py -- exp linear_gram, after the run (post hoc, not registered): the photon's functional
# Phi_s(g) = sum_{1<n<N} g(log n - L/2) sigma(n) n^-s on the cosine span against the pole's functional M0(g) = int g e^{-w/2},
# for s = 1/2, 1 (the registered exponents), 3/2 and 2.  Paper: sigma(n) has mean value zeta(2) n, so
# Phi_s(g) ~ zeta(2) N^{(2-s)/2} int g(w) e^{(2-s) w} dw, which is the pole's functional for even g exactly when s = 3/2.
# Usage: sage -python compute/sage/linear_gram/lg_posthoc.py DATADIR   -> DATADIR/posthoc.json
import os, sys, json, math
import numpy as np
sys.argv, argv = [sys.argv[0]], sys.argv
import linear_gram as lg          # the committed script's Span and sigma1 (imports only; its main() is not run)
out = {}
for p in (5003, 20021, 50021):
    N = p // 108; sp = lg.Span(N, 'cosine'); ns = np.array(lg.window_ns(N, 0.0)); sig = lg.sigma1(int(ns.max()))[ns]
    M0 = sp.win.M0; Ni = np.linalg.inv(sp.Nm); res = {}
    for name, s in (('1/2', 0.5), ('1', 1.0), ('3/2', 1.5), ('2', 2.0)):
        phi = sp.samples(ns, 0.0, s) @ sig
        cos = float(abs(phi @ Ni @ M0) / math.sqrt((phi @ Ni @ phi) * (M0 @ Ni @ M0)))
        ratio = float((phi @ Ni @ M0) / (M0 @ Ni @ M0))
        res[name] = {'cos(Phi_s, M0) in the L2 dual metric': cos, 'd of Phi Phi^T to the pole term': math.sqrt(max(0.0, 1 - cos ** 4)),
                     'best multiple of M0': ratio, 'zeta(2) N^((2-s)/2)': (math.pi ** 2 / 6) * N ** ((2 - s) / 2)}
    out[str(p)] = res
    print(p, json.dumps(res))
json.dump(out, open(os.path.join(argv[1], 'posthoc.json'), 'w'), indent=1)

# Second post hoc item: the registered candidates at the exponent 3/2 (a = 0 and a*), with the same null.
lg.SIGMAS = {'3/2': 1.5}
out2 = {}
for p in (5003, 20021, 50021):
    N = p // 108; rows = lg.Rows(p, argv[1]); pencil_ok = 4 * (N - 1) ** 2 < rows.NMAX + 1
    out2[str(p)] = {}
    for kind in lg.SPANS:
        sp = lg.Span(N, kind)
        cand = lg.level_candidates(rows, sp, p, N, pencil_ok); null = lg.run_null(sp, p, N, rows, pencil_ok)
        tab = {}
        for k, c in cand.items():
            if not isinstance(c.get('d'), dict): tab[k] = {'d': c['d'], 'coef': c['coef']}; continue
            tab[k] = {'d': c['d'], 'c': c['c'], 'd_in': c.get('d_in'), 'd_out': c.get('d_out'), 'pieces': c['pieces'],
                      'inertia': c['inertia'], 'mirror_cos': c.get('mirror_cos')}
            if k in null:
                tab[k]['null'] = {t: {'min': v[0], 'median': float(np.median(v)), 'share': float(np.mean(np.array(v) <= c['d'][t]))}
                                  for t, v in null[k].items()}
            print(p, kind, k, {t: round(v, 3) for t, v in c['d'].items()},
                  {t: (round(n['min'], 3), round(n['share'], 2)) for t, n in tab[k].get('null', {}).items()},
                  'pieces', {t: round(v, 3) for t, v in c['pieces'].items()}, c['inertia'], c.get('mirror_cos'))
        out2[str(p)][kind] = tab
json.dump({'photon functional': out, 'exponent 3/2': out2}, open(os.path.join(argv[1], 'posthoc.json'), 'w'), indent=1)
