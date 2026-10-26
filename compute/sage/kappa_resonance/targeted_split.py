"""at each DH crossing on the targeted spans: the explicit-formula split along the crossing eigenvector,
v^T Q v = v^T G_line v + v^T S_off v (= 0 at the crossing), and the inertia of S_off; plus the same split at L* -/+ 0.5."""
import sys, json, math
import numpy as np
from scipy.linalg import eigh
cr = json.load(open('data/targeted_crossings.json'))
out = {}
for key, oc in (('85.699_cos2', '85.6993484853776'), ('85.699_none', '85.6993484853776'), ('114.16_cos2', '114.16334273075698'), ('114.16_none', '114.16334273075698')):
    tp = key.split('_')[1]
    sys.argv = ['t', oc, tp, '2', '7', '0.005', '/dev/null']
    g = {}; exec(open('targeted.py').read().split("if __name__ == '__main__':")[0], g)
    Lc = cr[key]['DH']['changes'][0]['L']
    rows = []
    for L in (Lc - 0.5, Lc - 0.1, Lc, Lc + 0.1, Lc + 0.5):
        F, Nm, ns = g['forms'](L)
        ev, V = eigh(0.5 * (F['DH'] + F['DH'].T), Nm)
        v = V[:, 0]
        S = F['DH_Soff']; G = F['DH_line']
        es = eigh(0.5 * (S + S.T), Nm, eigvals_only=True)
        sc = max(abs(es))
        rows.append({'L': L, 'lam_min_Q': float(ev[0]), 'vGv': float(v @ G @ v), 'vSv': float(v @ S @ v),
                     'lam_min_Gline': float(eigh(0.5 * (G + G.T), Nm, eigvals_only=True)[0]),
                     'Soff_inertia(+,0,-)': [int((es > 1e-10 * sc).sum()), int((abs(es) <= 1e-10 * sc).sum()), int((es < -1e-10 * sc).sum())],
                     'Soff_eigs_nonzero': [float(x) for x in es if abs(x) > 1e-10 * sc]})
    out[key] = rows
    print('== %s  crossing L* = %.6f' % (key, Lc))
    for r in rows:
        print('  L=%.4f lam_min(Q)=%+.5f  v.G_line.v=%+.5f  v.S_off.v=%+.5f  lam_min(G_line)=%.3e  S_off inertia %s eigs %s' % (
            r['L'], r['lam_min_Q'], r['vGv'], r['vSv'], r['lam_min_Gline'], r['Soff_inertia(+,0,-)'], ['%.4f' % x for x in r['Soff_eigs_nonzero']]))
json.dump(out, open('data/targeted_split.json', 'w'), indent=1)
