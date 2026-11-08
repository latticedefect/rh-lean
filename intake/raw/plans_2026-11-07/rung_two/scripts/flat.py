import numpy as np
from numpy.polynomial.legendre import leggauss, Legendre
from scipy.linalg import eigh, null_space
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); a = L/2; l2 = float(mlog(2)); c2 = np.sqrt(2)*l2
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
xw, ww = leggauss(600); w = xw*a; wq = ww*a; u = xw
def m1_of(t1):  # min of K2 on [t1, t1 + 400] (k increasing beyond; checked numerically)
    tt = np.linspace(t1, t1 + 400, 40001)
    return min(kfun(t) - c2*np.cos(t*l2) for t in tt[::20]) if False else np.min(np.array([kfun(t) for t in tt[::10]]) - c2*np.cos(tt[::10]*l2))
tau_cache = {}
def run(t1, N, bump):
    B = np.array([((1 - u*u)**2 if bump else 1.0) * Legendre.basis(2*k)(u) for k in range(N)])
    G = (B*wq) @ B.T; c = (B*wq) @ np.cosh(w/2)
    tau = np.linspace(0, t1, int(t1*200) + 1); dt = tau[1] - tau[0]
    Wt = np.full_like(tau, dt); Wt[0] = Wt[-1] = dt/2
    if t1 not in tau_cache: tau_cache[t1] = np.array([kfun(t) for t in tau]) - c2*np.cos(tau*l2)
    K2 = tau_cache[t1]; m1 = m1_of(t1)
    Gh = (np.cos(np.outer(tau, w))*wq) @ B.T
    Qt = (Gh*((K2 - m1)*Wt)[:, None]).T @ Gh/np.pi + m1*G
    P = null_space(c[None, :])
    lam = eigh(P.T @ Qt @ P, P.T @ G @ P, eigvals_only=True)
    return m1, lam[0], lam[1]
for t1 in [20, 30, 50, 100, 200]:
    for N in [12, 20, 28]:
        for bump in [True, False]:
            m1, l1, l2_ = run(t1, N, bump)
            print("tau1=%-4d m1=%.4f N=%-3d %-8s min Qtilde = % .6e  next = %.4f" % (t1, m1, N, "bump" if bump else "legendre", l1, l2_), flush=True)
