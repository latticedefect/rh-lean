"""crossings of the DH lowest eigenvalues on the targeted spans; bisection with the same closed-form instrument."""
import sys, json, math
import numpy as np
res = {}
for oc in ('85.6993484853776', '114.16334273075698'):
    for tp in ('cos2', 'none'):
        sys.argv = ['t', oc, tp, '2', '7', '0.005', '/dev/null']
        g = {}
        exec(open('targeted.py').read().split("if __name__ == '__main__':")[0], g)
        recs = [json.loads(l) for l in open('data/targeted_%s_%s.jsonl' % (oc.split('.')[0], tp))]
        Ls = np.array([r['L'] for r in recs])
        out = {}
        for k in ('DH', 'chi4', 'zeta', 'DH_line', 'DH_Soff'):
            E = np.array([r[k] for r in recs])
            kap = (E < 0).sum(axis=1) if k not in ('DH_line',) else (E < -1e-9).sum(axis=1)
            ch = [i for i in range(1, len(Ls)) if kap[i] != kap[i - 1]]
            out[k] = {'kappa_first': int(kap[0]), 'kappa_last': int(kap[-1]), 'n_changes': len(ch), 'min_eig_min': float(E[:, 0].min()),
                      'changes': []}
            for i in ch[:12]:
                # which eigenvalue crosses: index of eigenvalue that changes sign
                a, b = Ls[i - 1], Ls[i]
                idx = int(min(kap[i - 1], kap[i]))
                if k in ('DH', 'chi4', 'zeta'):
                    def f(L):
                        F, Nm, ns = g['forms'](L)
                        return g['eig'](F[k], Nm)[idx]
                    fa, fb = f(a), f(b)
                    for _ in range(40):
                        m = 0.5 * (a + b); fm = f(m)
                        if (fm > 0) == (fa > 0): a, fa = m, fm
                        else: b, fb = m, fm
                    Lc = 0.5 * (a + b)
                    h = 1e-5
                    slope = (f(Lc + h) - f(Lc - h)) / (2 * h)
                    gap_other = [float(x) for x in g['eig'](g['forms'](Lc)[0][k], g['forms'](Lc)[1])[max(idx - 1, 0):idx + 2]]
                    out[k]['changes'].append({'L': Lc, 'kappa_from': int(kap[i - 1]), 'kappa_to': int(kap[i]), 'eig_index': idx,
                                              'slope': slope, 'eigs_at_crossing': gap_other, 'N=e^L': math.exp(Lc),
                                              'nearest_log_n': int(round(math.exp(Lc))), 'dist_to_log_nearest_int': Lc - math.log(round(math.exp(Lc)))})
                else:
                    out[k]['changes'].append({'L_between': [float(Ls[i - 1]), float(Ls[i])], 'kappa_from': int(kap[i - 1]), 'kappa_to': int(kap[i])})
        res['%s_%s' % (oc[:6], tp)] = out
        print('== oc %s taper %s' % (oc, tp))
        for k, v in out.items():
            print('  %-8s kappa %d -> %d, %d changes, min eig %.4g' % (k, v['kappa_first'], v['kappa_last'], v['n_changes'], v['min_eig_min']))
            for c in v['changes']:
                print('      ', c)
json.dump(res, open('data/targeted_crossings.json', 'w'), indent=1)
