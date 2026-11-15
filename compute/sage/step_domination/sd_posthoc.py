# sd_posthoc.py -- written after the run of exp step_domination (control C7 failed its tolerance).  Convergence of the
# window basis: the photon-free least eigenvalues at levels 2 and 3 (widen_budget: 0.5470, 9.451e-4), the full least
# eigenvalue at level 3, and the step form's least eigenvalue at n = 2, 3, eps = 1/2, for N = 24, 36, 48, 72, 96.
# Rayleigh-Ritz values on nested bases decrease to the true infimum.  Same functions and grids as the run.
# Usage: sage -python compute/sage/step_domination/sd_posthoc.py DATADIR   (writes DATADIR/posthoc.json)
import sys, os, json, math, importlib.util
import numpy as np
from scipy.linalg import null_space

spec = importlib.util.spec_from_file_location('sd', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'step_domination.py'))
sd = importlib.util.module_from_spec(spec); spec.loader.exec_module(sd)

H2 = 0.005
tau = H2 * np.arange(0, int(round(2000.0 / H2)) + 1)
out = {}
for N in (24, 36, 48, 72, 96):
    row = {}
    for x in (2.0, 3.0):
        L = math.log(x)
        gh = sd.basis_hat(L, N, tau)
        A = sd.sym_matrix(gh, sd.F(x, tau, 'K'), H2)
        G, pole = sd.basis_direct(L, N)
        Z = null_space(pole[None, :])
        row['lambda%d_photon_free' % int(x)] = sd.least_eig(Z.T @ A @ Z, Z.T @ G @ Z)
        row['lambda%d_full' % int(x)] = sd.least_eig(A, G)
        row['cond_G_level%d' % int(x)] = float(np.linalg.cond(G))
    for n in (2, 3):
        L = math.log(n + 1); lam = L / math.log(n)
        gh = sd.basis_hat(L, N, tau)
        A = sd.sym_matrix(gh, sd.F(n + 1, tau, 'K'), H2); B = sd.sym_matrix(gh, sd.F(n, lam * tau, 'K'), H2)
        G, _ = sd.basis_direct(L, N)
        row['step_n%d_eps0.5' % n] = sd.least_eig(A - 0.5 * B, G)
        row['kappa_n%d' % n] = sd.kappa(A, B, G)
    out[str(N)] = row
    print('N=%d  lam2_pf %.5f  lam3_pf %.4e  lam3_full %.3e  step n=2 %.5f  n=3 %.5f  kappa2 %s  cond G %.1e' % (
        N, row['lambda2_photon_free'], row['lambda3_photon_free'], row['lambda3_full'], row['step_n2_eps0.5'],
        row['step_n3_eps0.5'], row['kappa_n2'], row['cond_G_level3']), flush=True)
json.dump(out, open(os.path.join(sys.argv[1], 'posthoc.json'), 'w'), indent=1)
