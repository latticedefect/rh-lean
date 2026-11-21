# Quick test (not a receipt): minimise F(mu) = \int\int log|s-t| dmu dmu + log \int mu^2 over probability densities on [0,1]
# (scale invariant). The weighted-Vandermonde auxiliary's excess per copy is E/m = c(mu) x + O(1) with
# c(mu) = F(mu) + 1 + gamma (x = N / \int mu^2 already carries the factor); PNT forces F >= -(1+gamma) = -1.57722.
# Is the infimum -(1+gamma)?
# Piecewise-constant mu on M bins, exact bin-average log kernel from Phi(u) = u^2 log|u|/2 - 3u^2/4 (Phi'' = log|u|).
import numpy as np
from scipy.optimize import minimize
GAMMA = 0.5772156649015329

def Phi(u):
    u = np.abs(u)
    with np.errstate(divide='ignore', invalid='ignore'):
        r = np.where(u > 0, u * u * np.log(u) / 2 - 0.75 * u * u, 0.0)
    return r

def kernel(M):
    h = 1.0 / M
    d = np.arange(M) * h
    row = (Phi(d + h) + Phi(d - h) - 2 * Phi(d)) / (h * h)   # average of log|s-t| over two bins at offset d
    i = np.arange(M)
    return row[np.abs(i[:, None] - i[None, :])]

def F_of(w, K, M):
    return w @ K @ w + np.log(M * np.sum(w * w))

def minimise(M, K):
    def obj(z):
        w = np.exp(z - z.max()); w /= w.sum()
        S = np.sum(w * w)
        f = w @ K @ w + np.log(M * S)
        g_w = 2 * K @ w + 2 * w / S
        g_z = w * (g_w - w @ g_w)
        return f, g_z
    t = (np.arange(M) + 0.5) / M
    z0 = np.log(np.sin(np.pi * t))
    r = minimize(obj, z0, jac=True, method='L-BFGS-B', options={'maxiter': 20000, 'ftol': 1e-15, 'gtol': 1e-12})
    w = np.exp(r.x - r.x.max()); w /= w.sum()
    return F_of(w, K, M), w

print(f"target -(1+gamma) = {-(1 + GAMMA):.6f}")
for M in [50, 100, 200, 400, 800]:
    K = kernel(M)
    t = (np.arange(M) + 0.5) / M
    flat = np.ones(M) / M
    s = np.sin(np.pi * t); s /= s.sum()
    Fmin, w = minimise(M, K)
    c = Fmin + 1 + GAMMA
    c_sin = F_of(s, K, M) + 1 + GAMMA
    mid = w[M // 2] * M
    edge = w[0] * M
    q = w[M // 4] * M
    print(f"M={M:4d}  F(flat)={F_of(flat, K, M):.6f}  F(sin)={F_of(s, K, M):.6f}  F*={Fmin:.6f}  c(sin)={c_sin:+.6f}  c*=F*+1+gamma={c:+.6f}"
          f"  shape: mu(0)~{edge:.3f} mu(1/4)~{q:.3f} mu(1/2)~{mid:.3f}", flush=True)
np.savetxt('intake/raw/plans_2026-11-21/level_z/scratch/min_shape_M800.txt', w * 800, fmt='%.6f')
