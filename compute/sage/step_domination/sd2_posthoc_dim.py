# sd2_posthoc_dim.py -- written after the run of exp step_domination_v2 (Tom: "at what dimension?").  The step form
# A - (1/2) B of the run on the nested subspaces spanned by the first d basis windows (box, then the tapered cosines
# k = 0, 1, ...), d = 1 .. 12: least eigenvalue on all windows of the subspace and on its photon-free part (dimension d - 1).
# Usage: sage -python compute/sage/step_domination/sd2_posthoc_dim.py DATADIR   (writes DATADIR/posthoc_dim.json)
import sys, os, json, math, importlib.util
import numpy as np
from scipy.linalg import null_space

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('v2', os.path.join(here, 'step_domination_v2.py'))
v2 = importlib.util.module_from_spec(spec); spec.loader.exec_module(v2)
sd = v2.sd

out = {}
for n in (2, 3, 4):
    L = math.log(n + 1); lam = L / math.log(n); h = L / 2.0
    N = 36
    gh = v2.basis_hat(L, N, v2.TAU)
    A = v2.form(L, N, sd.F(n + 1, v2.TAU, 'K'), v2.W_box(n + 1, h), gh)
    B = v2.form(L, N, sd.F(n, lam * v2.TAU, 'K'), lam * v2.W_box(n, h / lam), gh)
    G, pole = v2.basis_direct(L, N)
    rows = []
    for d in range(1, 13):
        a, b, g, p = A[:d, :d], B[:d, :d], G[:d, :d], pole[:d]
        row = {'d': d, 'step_half': sd.least_eig(a - 0.5 * b, g), 'level': sd.least_eig(a, g), 'lower': sd.least_eig(b, g)}
        if d >= 2:
            Z = null_space(p[None, :])
            row['step_half_photon_free'] = sd.least_eig(Z.T @ (a - 0.5 * b) @ Z, Z.T @ g @ Z)
            row['level_photon_free'] = sd.least_eig(Z.T @ a @ Z, Z.T @ g @ Z)
        rows.append(row)
    out[str(n)] = rows
    print('n=%d  step(1/2), all windows, d = 1..12: %s' % (n, ' '.join('%.3f' % r['step_half'] for r in rows)), flush=True)
    print('n=%d  step(1/2), photon-free, d = 2..12: %s' % (n, ' '.join('%.3f' % r['step_half_photon_free'] for r in rows[1:])), flush=True)
    print('n=%d  level form, all windows, d = 1..12: %s' % (n, ' '.join('%.2e' % r['level'] for r in rows)), flush=True)
json.dump(out, open(os.path.join(sys.argv[1], 'posthoc_dim.json'), 'w'), indent=1)
