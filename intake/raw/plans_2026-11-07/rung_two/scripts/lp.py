import numpy as np
from scipy.optimize import linprog
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); l2 = float(mlog(2))
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
def photonK(t):  # int_{-L}^{L} cosh(u/2) cos(t u) du, closed form
    # = 2 * Re int_0^L cosh(u/2) e^{i t u} du
    a = 0.5
    def I(b):  # int_0^L e^{b u} cos(t u) du
        return (np.exp(b*L)*(b*np.cos(t*L) + t*np.sin(t*L)) - b)/(b*b + t*t)
    return I(a) + I(-a)
def Fj(a, t):  # int_L^inf e^{-a(u-L)} cos(t u) du
    return (a*np.cos(t*L) - t*np.sin(t*L))/(a*a + t*t)
def run(J, T, n, extra_cos=False, label=""):
    tau = np.concatenate([np.linspace(1e-4, 30, int(n*0.6)), np.linspace(30, T, int(n*0.4))])
    K2 = np.array([kfun(t) for t in tau]) - np.sqrt(2)*l2*np.cos(tau*l2)
    cols = [Fj(2*j + 0.5, tau) for j in range(J)]
    cols.append(photonK(tau))
    if extra_cos: cols.append(np.cos(tau*L))
    A = np.array(cols).T          # constraint: K2 + A x >= eps  ->  -A x + eps <= K2
    nv = A.shape[1]
    c = np.zeros(nv + 1); c[-1] = -1.0          # maximize eps
    A_ub = np.hstack([-A, np.ones((len(tau), 1))])
    bounds = [(-1e4, 1e4)]*nv + [(None, 1.0)]
    r = linprog(c, A_ub=A_ub, b_ub=K2, bounds=bounds, method="highs")
    eps = -r.fun if r.status == 0 else None
    x = r.x[:-1] if r.status == 0 else None
    # verify on a 10x finer grid
    tv = np.concatenate([np.linspace(1e-4, 30, 6000), np.linspace(30, T, 4000)])
    Kv = np.array([kfun(t) for t in tv]) - np.sqrt(2)*l2*np.cos(tv*l2)
    colsv = [Fj(2*j + 0.5, tv) for j in range(J)] + [photonK(tv)] + ([np.cos(tv*L)] if extra_cos else [])
    val = Kv + np.array(colsv).T @ x
    print("%-28s J=%-3d T=%-5d eps_LP=% .4e  eps_ver=% .4e  argmin=%.3f  photon c=% .4f" % (label, J, T, eps, val.min(), tv[val.argmin()], x[J]))
    return x
for J in [1, 2, 4, 8, 16]:
    run(J, 120, 3000, label="throat modes + photon")
for J in [4, 16]:
    run(J, 120, 3000, extra_cos=True, label="+ cos(tau L) point mass")
