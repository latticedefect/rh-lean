import numpy as np
from scipy.optimize import linprog
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); l2 = float(mlog(2)); c2 = np.sqrt(2)*l2
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
def photonK(t):
    def I(b): return (np.exp(b*L)*(b*np.cos(t*L) + t*np.sin(t*L)) - b)/(b*b + t*t)
    return I(0.5) + I(-0.5)
def Fexp(a, t): return (a*np.cos(t*L) - t*np.sin(t*L))/(a*a + t*t)
def Fexp1(a, t):
    z = a - 1j*t; return np.real(np.exp(1j*t*L)/(z*z))
def cols(tau, rates, shifts):
    return np.array([Fexp(a, tau) for a in rates] + [Fexp1(a, tau) for a in rates] + [photonK(tau)] + [np.cos(tau*(L + d)) for d in shifts]).T
def tailB(T, rates, shifts):
    # sup_{tau>=T} |col(tau)|, valid for T >= max rate
    B = [(a + T)/(a*a + T*T) for a in rates] + [1/(a*a + T*T) for a in rates]
    B += [(np.exp(0.5*L)*(0.5 + T) + 0.5 + np.exp(-0.5*L)*(0.5 + T) + 0.5)/(0.25 + T*T)]
    B += [1.0 for d in shifts]
    return np.array(B)
def run(rates, shifts, T, h, label):
    tau = np.arange(1e-4, T, h)
    K2 = np.array([kfun(t) for t in tau]) - c2*np.cos(tau*l2)
    A = cols(tau, rates, shifts); nv = A.shape[1]
    # x = xp - xm, eps ; minimize -eps
    cvec = np.zeros(2*nv + 1); cvec[-1] = -1
    Aub = np.hstack([-A, A, np.ones((len(tau), 1))])
    # tail: sum B|x| + eps <= k(T) - c2   (k increasing on [T, inf))
    B = tailB(T, rates, shifts)
    Aub = np.vstack([Aub, np.concatenate([B, B, [1.0]])])
    bub = np.concatenate([K2, [kfun(T) - c2]])
    r = linprog(cvec, A_ub=Aub, b_ub=bub, bounds=[(0, None)]*(2*nv) + [(None, 1.0)], method="highs")
    if r.status != 0: print(label, "status", r.status); return
    x = r.x[:nv] - r.x[nv:2*nv]
    tv = np.arange(1e-4, T, h/10)
    val = np.array([kfun(t) for t in tv]) - c2*np.cos(tv*l2) + cols(tv, rates, shifts) @ x
    print("%-30s cols=%-4d T=%-4d h=%.3f eps_LP=% .4e eps_ver=% .4e argmin=%.3f sum|x|=%.2f photon c=%.4f" % (label, nv, T, h, -r.fun, val.min(), tv[val.argmin()], abs(x).sum(), x[2*len(rates)]))
    return x
throat = [2*j + 0.5 for j in range(12)]
geo = list(np.geomspace(0.05, 40, 30))
run(throat, [], 150, 0.05, "throat rates")
run(geo, [], 150, 0.05, "geometric rates")
run(geo, list(np.linspace(0, 3, 31)), 150, 0.05, "geometric + 31 point masses")
run(geo, list(np.linspace(0, 3, 31)), 400, 0.05, "geometric + 31 pm, T=400")
