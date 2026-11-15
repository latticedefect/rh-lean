# sd2_posthoc.py -- written after the run of exp step_domination_v2 (Tom: "are you thinking and acconting for the photno").
# The same matrices as the run (box + tapered basis), restricted to the photon-free level-(n+1) windows (zero pole moment):
# least eigenvalue of the step form A - (1 - eps) B at eps = 1/2, 1/10, and kappa on that subspace; also the pole moment
# of the stretched window, which the stretch does not keep at zero: the largest value of M0(g_stretched)^2 / ||g||^2 over
# photon-free g, and the step with the lower form's pole term removed (B minus 2 M0(g_stretched)^2).
# Usage: sage -python compute/sage/step_domination/sd2_posthoc.py DATADIR   (writes DATADIR/posthoc_photon.json)
import sys, os, json, math, importlib.util
import numpy as np
from scipy.linalg import null_space, eigh

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('v2', os.path.join(here, 'step_domination_v2.py'))
v2 = importlib.util.module_from_spec(spec); spec.loader.exec_module(v2)
sd = v2.sd

out = {}
for n in (2, 3, 4):
    L = math.log(n + 1); lam = L / math.log(n); h = L / 2.0
    kernA = sd.F(n + 1, v2.TAU, 'K'); kernB = sd.F(n, lam * v2.TAU, 'K')
    bbA = v2.W_box(n + 1, h); bbB = lam * v2.W_box(n, h / lam)
    for N in (36, 48):
        gh = v2.basis_hat(L, N, v2.TAU)
        A = v2.form(L, N, kernA, bbA, gh); B = v2.form(L, N, kernB, bbB, gh)
        G, pole = v2.basis_direct(L, N)
        # pole moment of the stretched window g_s(w) = sqrt(lam) g(lam w): M0(g_s) = lam^{-1/2} int g(v) e^{-v/(2 lam)} dv
        w = np.linspace(-L / 2, L / 2, 20001); hw = w[1] - w[0]
        wt = np.ones(len(w)); wt[1:-1:2] = 4.0; wt[2:-1:2] = 2.0; wt *= hw / 3.0
        beta = (1.0 - (2.0 * w / L) ** 2) ** 2
        g = np.vstack([np.ones(len(w))[None, :]] + [(np.cos(2 * math.pi * k * w / L) * beta)[None, :] for k in range(N - 1)])
        pole_s = (g * wt) @ np.exp(-w / (2.0 * lam)) / math.sqrt(lam)
        Z = null_space(pole[None, :])
        Az, Bz, Gz = Z.T @ A @ Z, Z.T @ B @ Z, Z.T @ G @ Z
        Pz = Z.T @ np.outer(pole_s, pole_s) @ Z
        row = {'photon_free_level_min': sd.least_eig(Az, Gz),
               'step_eps0.5_photon_free': sd.least_eig(Az - 0.5 * Bz, Gz),
               'step_eps0.1_photon_free': sd.least_eig(Az - 0.9 * Bz, Gz),
               'kappa_photon_free': sd.kappa(Az, Bz, Gz),
               'max_stretched_pole_sq_over_norm': float(eigh(Pz, Gz, eigvals_only=True)[-1]),
               'step_eps0.5_photon_free_lower_pole_removed': sd.least_eig(Az - 0.5 * (Bz - 2.0 * Pz), Gz),
               'kappa_photon_free_lower_pole_removed': sd.kappa(Az, Bz - 2.0 * Pz, Gz)}
        out['%d|%d' % (n, N)] = row
        print('n=%d N=%d  PF level min %.4e  step(1/2) PF %.5f  step(1/10) PF %.5f  kappa PF %.3e  max M0(g_s)^2/|g|^2 %.4f  '
              'pole-removed: step(1/2) %.5f kappa %.3e' % (n, N, row['photon_free_level_min'], row['step_eps0.5_photon_free'],
              row['step_eps0.1_photon_free'], row['kappa_photon_free'], row['max_stretched_pole_sq_over_norm'],
              row['step_eps0.5_photon_free_lower_pole_removed'], row['kappa_photon_free_lower_pole_removed']), flush=True)
json.dump(out, open(os.path.join(sys.argv[1], 'posthoc_photon.json'), 'w'), indent=1)
