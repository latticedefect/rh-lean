# dual certificate search for the n = 2 rung: find eta(τ) = Σ c_m cos(t_m τ), t_m ≥ log 3, with w + eta ≥ s (τ²+¼)² on [0, 40]
import math, numpy as np
from scipy.special import psi
from scipy.optimize import linprog
L3 = math.log(3); c2 = math.sqrt(2) * math.log(2)
tau = np.concatenate([np.arange(0, 30, 0.005), np.arange(30, 60, 0.05)])
k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
K2 = k - c2 * np.cos(tau * math.log(2))
wt = (tau ** 2 + 0.25) ** 2
w = wt * K2
for tmax, dt in ((6.0, 0.05), (12.0, 0.05), (20.0, 0.05)):
    ts = np.arange(L3 + 1e-3, tmax, dt)
    C = np.cos(np.outer(tau, ts))                    # n_tau x n_t
    # variables: c (n_t, free), s ; maximize s  s.t.  w + C c - s*wt >= 0 ; |c| <= B
    nt = len(ts)
    A_ub = np.hstack([-C, wt[:, None]])              # -(C c) + s wt <= w
    b_ub = w
    cobj = np.zeros(nt + 1); cobj[-1] = -1.0
    bounds = [(-1e4, 1e4)] * nt + [(None, 10.0)]
    r = linprog(cobj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    s = -r.fun if r.status == 0 else None
    print(f"t in [log3, {tmax}] step {dt}: status {r.status}, best margin s = {s}")
    if s is not None:
        cvec = r.x[:-1]; f = (w + C @ cvec) / wt
        i = np.argmin(f); print(f"   min (w+eta)/wt = {f.min():.3e} at tau = {tau[i]:.3f};  sum|c| = {np.abs(cvec).sum():.3e}")
