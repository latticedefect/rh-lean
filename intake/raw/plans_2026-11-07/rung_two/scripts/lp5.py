import numpy as np
from math import factorial
from scipy.optimize import linprog
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); l2 = float(mlog(2)); c2 = np.sqrt(2)*l2
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
def photonK(t):
    def I(b): return (np.exp(b*L)*(b*np.cos(t*L) + t*np.sin(t*L)) - b)/(b*b + t*t)
    return I(0.5) + I(-0.5)
def Fk(a, k, t):   # int_L^inf (u-L)^k e^{-a(u-L)} cos(t u) du / k!  = Re e^{itL} / (a - it)^{k+1}
    z = a - 1j*t; return np.real(np.exp(1j*t*L)/z**(k + 1))
def build(tau, rates, K, shifts):
    return np.array([Fk(a, k, tau) for a in rates for k in range(K + 1)] + [photonK(tau)] + [np.cos(tau*(L + d)) for d in shifts]).T
def tailB(T, rates, K, shifts):
    B = [1/np.hypot(a, T)**(k + 1) for a in rates for k in range(K + 1)]
    B += [(np.exp(0.5*L)*(0.5 + T) + 0.5 + np.exp(-0.5*L)*(0.5 + T) + 0.5)/(0.25 + T*T)]
    return np.array(B + [1.0]*len(shifts))
def grid(T, h0, h1): return np.unique(np.concatenate([np.arange(0, 2, h0/5), np.arange(2, 40, h0), np.arange(40, T, h1)]))
def run(rates, K, shifts, T, label):
    tau = grid(T, 0.01, 0.04); tau[0] = 1e-6
    K2 = np.array([kfun(t) for t in tau]) - c2*np.cos(tau*l2)
    A = build(tau, rates, K, shifts); nv = A.shape[1]
    cvec = np.zeros(2*nv + 1); cvec[-1] = -1; B = tailB(T, rates, K, shifts)
    Aub = np.vstack([np.hstack([-A, A, np.ones((len(tau), 1))]), np.concatenate([B, B, [1.0]])])
    r = linprog(cvec, A_ub=Aub, b_ub=np.concatenate([K2, [kfun(T) - c2]]), bounds=[(0, None)]*(2*nv) + [(None, 1.0)], method="highs")
    if r.status != 0: print(label, "status", r.status); return
    x = r.x[:nv] - r.x[nv:2*nv]
    tv = grid(T, 0.01/8, 0.04/8); tv[0] = 1e-6
    val = np.array([kfun(t) for t in tv]) - c2*np.cos(tv*l2) + build(tv, rates, K, shifts) @ x
    print("%-40s cols=%-4d eps_LP=% .4e eps_ver=% .4e argmin=%.3f" % (label, nv, -r.fun, val.min(), tv[val.argmin()]), flush=True)
rates = list(np.geomspace(0.5, 40, 30))
run(rates, 3, [], 400, "30 rates x k=0..3")
run(rates, 3, list(np.linspace(0, 6, 61)), 400, "30 rates x k=0..3 + 61 point masses")
run(list(np.geomspace(0.5, 60, 40)), 3, list(np.linspace(0, 8, 161)), 600, "40 rates x k=0..3 + 161 pm, T=600")
