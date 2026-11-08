import numpy as np
from scipy.optimize import linprog
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); l2 = float(mlog(2)); c2 = np.sqrt(2)*l2
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
def Fk(a, k, t): z = a - 1j*t; return np.real(np.exp(1j*t*L)/z**(k + 1))
def build(tau, rates, K, shifts):
    wgt = (tau**2 + 0.25)**2
    c = [Fk(a, k, tau)/wgt for a in rates for k in range(K + 1)] + [np.cos(tau*(L + d))/wgt for d in shifts]
    return np.array(c).T
def tailB(T, rates, K, shifts):
    w = (T*T + 0.25)**2
    return np.array([1/np.hypot(a, T)**(k + 1)/w for a in rates for k in range(K + 1)] + [1/w]*len(shifts))
def grid(T, h0, h1): return np.unique(np.concatenate([np.arange(0, 2, h0/5), np.arange(2, 40, h0), np.arange(40, T, h1)]))
def run(rates, K, shifts, T, label, method="highs-ds"):
    tau = grid(T, 0.01, 0.04); tau[0] = 1e-6
    K2 = np.array([kfun(t) for t in tau]) - c2*np.cos(tau*l2)
    A = build(tau, rates, K, shifts); nv = A.shape[1]
    s = np.abs(A).max(axis=0); A = A/s; B = tailB(T, rates, K, shifts)/s
    cvec = np.zeros(2*nv + 1); cvec[-1] = -1
    Aub = np.vstack([np.hstack([-A, A, np.ones((len(tau), 1))]), np.concatenate([B, B, [1.0]])])
    r = linprog(cvec, A_ub=Aub, b_ub=np.concatenate([K2, [kfun(T) - c2]]), bounds=[(0, None)]*(2*nv) + [(None, 1.0)], method=method)
    if r.status != 0: print(label, "status", r.status, r.message[:60]); return None
    x = (r.x[:nv] - r.x[nv:2*nv])/s
    tv = grid(T, 0.01/8, 0.04/8); tv[0] = 1e-6
    val = np.array([kfun(t) for t in tv]) - c2*np.cos(tv*l2) + build(tv, rates, K, shifts) @ x
    print("%-44s cols=%-4d eps_LP=% .4e eps_ver=% .4e argmin=%.3f sum|x|=%.3e" % (label, nv, -r.fun, val.min(), tv[val.argmin()], abs(x).sum()), flush=True)
    return x
run([], 0, list(np.linspace(0, 4, 81)), 200, "81 point masses / (tau^2+1/4)^2")
run([], 0, list(np.linspace(0, 8, 161)), 200, "161 point masses / (tau^2+1/4)^2")
run(list(np.geomspace(0.5, 40, 20)), 2, list(np.linspace(0, 8, 161)), 200, "+ 20 rates x k=0..2")
