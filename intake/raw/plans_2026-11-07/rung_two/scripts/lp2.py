import numpy as np
from scipy.optimize import linprog
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); l2 = float(mlog(2))
kcache = {}
def kfun(t):
    return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
def photonK(t):
    def I(b): return (np.exp(b*L)*(b*np.cos(t*L) + t*np.sin(t*L)) - b)/(b*b + t*t)
    return I(0.5) + I(-0.5)
def Fexp(a, t): return (a*np.cos(t*L) - t*np.sin(t*L))/(a*a + t*t)          # e^{-a(u-L)} on u > L
def Fexp1(a, t):  # (u-L) e^{-a(u-L)} on u > L: d/da of -Fexp
    z = a + 1j*t; return np.real(np.exp(1j*t*L)/(z*z))
def grid(T, n):
    return np.unique(np.concatenate([np.linspace(1e-4, 25, int(n*0.55)), np.geomspace(25, T, int(n*0.45))]))
def columns(tau, rates, shifts):
    cols = [Fexp(a, tau) for a in rates] + [Fexp1(a, tau) for a in rates] + [photonK(tau)] + [np.cos(tau*(L + d)) for d in shifts]
    return np.array(cols).T
def run(rates, shifts, T, n, label):
    tau = grid(T, n)
    K2 = np.array([kfun(t) for t in tau]) - np.sqrt(2)*l2*np.cos(tau*l2)
    A = columns(tau, rates, shifts); nv = A.shape[1]
    c = np.zeros(nv + 1); c[-1] = -1.0
    r = linprog(c, A_ub=np.hstack([-A, np.ones((len(tau), 1))]), b_ub=K2,
                bounds=[(-1e5, 1e5)]*nv + [(None, 1.0)], method="highs")
    if r.status != 0: print(label, "LP status", r.status, r.message); return
    x = r.x[:-1]
    tv = grid(T, 10*n)
    Kv = np.array([kfun(t) for t in tv]) - np.sqrt(2)*l2*np.cos(tv*l2)
    val = Kv + columns(tv, rates, shifts) @ x
    print("%-34s cols=%-4d T=%-5d eps_LP=% .4e eps_ver=% .4e argmin=%.3f max|x|=%.1e" % (label, nv, T, -r.fun, val.min(), tv[val.argmin()], abs(x).max()))
rates_throat = [2*j + 0.5 for j in range(16)]
rates_geo = list(np.geomspace(0.05, 60, 40))
run(rates_throat, [], 200, 2500, "throat rates, +(u-L)e^-a")
run(rates_geo, [], 200, 2500, "geometric rates 0.05..60")
run(rates_geo, list(np.linspace(0, 2, 21)), 200, 2500, "geo rates + 21 point masses")
run(rates_geo, list(np.linspace(0, 4, 41)), 400, 3000, "geo rates + 41 point masses")
