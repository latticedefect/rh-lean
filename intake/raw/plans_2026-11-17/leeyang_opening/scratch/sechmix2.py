"""Quick test, not a receipt (candidate C4 of NOTES.md). On [0, L]: is f''(u) = (log Phi)''(u) + 2 gamma, with
gamma = (1 + delta) |(log Phi)''(L)| / 2, a nonnegative mixture sum_j c_j eta_j^2 sech^2(eta_j u)? (Then
log Phi(u) + gamma u^2 = const + sum_j c_j log cosh(eta_j u) on [-L, L], the continuum form of the Curie-Weiss-Rademacher
representation, with integer multiplicities relaxed to c_j >= 0.) NNLS on 200 points, eta on a log grid.
Reported: relative residual max|fit - f''| / max f''."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "../../../../../compute/sage/sampled_polya"))
import numpy as np, mpmath as mp, sampled_polya as SP
from scipy.optimize import nnls
mp.mp.dps = 80
g = lambda u: mp.log(SP.Phi(mp, u))
for L in [1.0, 1.5]:
    for delta in [0.5, 2, 10, 100]:
        us = np.linspace(0, L, 200)
        d2 = np.array([float(mp.diff(g, mp.mpf(u), 2)) for u in us])
        gam = (1 + delta) * abs(d2[-1]) / 2
        f2 = d2 + 2 * gam
        etas = np.logspace(-2, 2.5, 500)
        A = np.array([[e * e / np.cosh(e * u) ** 2 for e in etas] for u in us])
        sc = f2.max()
        c, r = nnls(A / sc, f2 / sc, maxiter=20000)
        res = np.max(np.abs(A @ c - f2)) / sc
        nz = etas[c > 1e-12 * c.max()]
        print(f"L={L} delta={delta} gamma={gam:.4g} f''(0)={f2[0]:.4g} f''(L)={f2[-1]:.4g} rel_resid={res:.3e} abs_resid={res*sc:.3e} support eta in [{nz.min():.3g}, {nz.max():.3g}] ({len(nz)} atoms)", flush=True)
