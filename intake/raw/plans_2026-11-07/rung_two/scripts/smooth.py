import numpy as np
from numpy.polynomial.legendre import leggauss, Legendre
from scipy.linalg import eigh, null_space
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); a = L/2; l2 = float(mlog(2)); c2 = np.sqrt(2)*l2
k0 = float(psi(0, mp.mpf(1)/4) - mlog(mpi))
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
T = 1500.0
tau = np.concatenate([np.linspace(0, 100, 20001), np.linspace(100.02, T, 70000)])
kt = np.array([kfun(t) for t in tau[::10]]); kt = np.interp(tau, tau[::10], kt)
K2 = kt - c2*np.cos(tau*l2)
def kJ(t, J):
    aj = 2*np.arange(J) + 0.5
    return k0 + np.sum(2/aj[None, :] - 2*aj[None, :]/(aj[None, :]**2 + t[:, None]**2), axis=1)
def bw(t, d, p): return 1/(1 + (t/d)**(2*p))
xw, ww = leggauss(500); w = xw*a; wq = ww*a; u = xw
N = 28
B = np.array([Legendre.basis(2*k)(u) for k in range(N)])
G = (B*wq) @ B.T; cvec = (B*wq) @ np.cosh(w/2)
Gh = (np.cos(np.outer(tau, w))*wq) @ B.T
dt = np.diff(tau); Wt = np.zeros_like(tau); Wt[:-1] += dt/2; Wt[1:] += dt/2
GT = (Gh*Wt[:, None]).T @ Gh/np.pi           # (1/pi) int_0^T ghat ghat
P = null_space(cvec[None, :])
def margin(Kt, cinf):
    Q = (Gh*(Kt*Wt)[:, None]).T @ Gh/np.pi + cinf*(G - GT)   # tail beyond T at the flat level
    return eigh(P.T @ Q @ P, P.T @ G @ P, eigvals_only=True)[0]
kJcache = {}
def run(J, d, p, c, d2, p2, label=""):
    if J not in kJcache: kJcache[J] = kJ(tau, J)
    W = bw(tau, d, p); W2 = bw(tau, d2, p2)
    A = kJcache[J]*W + c*(1 - W)
    Pr = -c2*np.cos(tau*l2)*W2 - c2*(1 - W2)
    Kt = A + Pr
    viol = np.max(Kt - K2)
    cinf = c - c2
    flat = lambda t1: np.max(np.abs(Kt[tau >= t1] - cinf))
    m = margin(Kt, cinf)
    print("J=%-4d d=%-5g p=%-2d c=%-5g d2=%-5g p2=%-2d | max(Kt-K2)=% .2e  c_inf=%.3f  eta(60)=%.3f eta(100)=%.3f eta(200)=%.4f | margin=% .3e %s"
          % (J, d, p, c, d2, p2, viol, cinf, flat(60), flat(100), flat(200), m, label), flush=True)
print("reference: true form margin (K2, flat beyond T at k(T)-2S):", margin(K2, kfun(T) - c2))
for (J, d, p, c, d2, p2) in [(50, 35, 6, 1.4, 35, 6), (50, 40, 8, 1.5, 40, 8), (100, 45, 8, 1.6, 45, 8),
                             (100, 50, 10, 1.7, 50, 10), (200, 60, 10, 1.8, 60, 10), (100, 40, 8, 1.5, 60, 10)]:
    run(J, d, p, c, d2, p2)
