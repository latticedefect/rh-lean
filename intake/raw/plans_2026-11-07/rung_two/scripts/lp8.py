import os
import numpy as np
from scipy.optimize import linprog
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "lp7.py")).read().split("# sanity")[0])
def run2(rates, K, shifts, T, dip, label, method="highs-ipm"):
    tau = grid(T, 0.01, 0.04); tau[0] = 1e-6
    K2 = np.array([kfun(t) for t in tau]) - c2*np.cos(tau*l2)
    A = build(tau, rates, K, shifts, dip); nv = A.shape[1]
    s = np.abs(A).max(axis=0); A = A/s                          # column scaling
    B = tailB(T, rates, K, shifts, dip)/s
    cvec = np.zeros(2*nv + 1); cvec[-1] = -1
    Aub = np.vstack([np.hstack([-A, A, np.ones((len(tau), 1))]), np.concatenate([B, B, [1.0]])])
    r = linprog(cvec, A_ub=Aub, b_ub=np.concatenate([K2, [kfun(T) - c2]]), bounds=[(0, None)]*(2*nv) + [(None, 1.0)], method=method)
    if r.status != 0: print(label, "status", r.status, r.message[:80]); return
    x = (r.x[:nv] - r.x[nv:2*nv])/s
    tv = grid(T, 0.01/8, 0.04/8); tv[0] = 1e-6
    val = np.array([kfun(t) for t in tv]) - c2*np.cos(tv*l2) + build(tv, rates, K, shifts, dip) @ x
    ip = len(rates)*(K + 1)
    print("%-46s eps_LP=% .4e eps_ver=% .4e argmin=%.3f photon=%.4f dipole=%s" % (label, -r.fun, val.min(), tv[val.argmin()], x[ip], ("%.4f" % x[ip+1]) if dip else "-"), flush=True)
    return x
rates = list(np.geomspace(0.5, 60, 40)); pm = list(np.linspace(0, 8, 161))
run2(rates, 3, pm, 600, False, "photon only, scaled, T=600")
run2(rates, 3, pm, 600, True,  "photon + dipole, scaled, T=600")
run2(rates, 3, pm, 1500, True, "photon + dipole, scaled, T=1500")
