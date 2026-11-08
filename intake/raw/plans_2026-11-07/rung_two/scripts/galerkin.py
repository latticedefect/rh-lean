import numpy as np
from numpy.polynomial.legendre import leggauss, Legendre
from scipy.linalg import eigh, null_space
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); l2 = float(mlog(2)); c2 = np.sqrt(2)*l2
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
xw, ww = leggauss(400); w = xw*L/2; wq = ww*L/2           # nodes on [-L/2, L/2]
def basis(N):
    u = 2*w/L
    return np.array([(1 - u*u)**2 * Legendre.basis(2*k)(u) for k in range(N)])
for N in [4, 8, 12, 16, 20]:
    B = basis(N)
    G = (B*wq) @ B.T                                       # Gram  int g_k g_l
    m0 = (B*wq) @ np.exp(-w/2)                              # pole moments
    tau = np.concatenate([np.linspace(0, 60, 6001), np.linspace(60.01, 600, 20000)])
    dt = np.diff(tau); 
    Kt = np.array([kfun(t) for t in tau]) - c2*np.cos(tau*l2)
    C = np.cos(np.outer(tau, w))                           # (ntau, nw)
    Ghat = (C*wq) @ B.T                                    # ghat_k(tau)
    # Q_kl = (1/pi) int_0^inf ghat_k ghat_l K dtau  (trapezoid)
    Wt = np.zeros_like(tau); Wt[:-1] += dt/2; Wt[1:] += dt/2
    Q = (Ghat*(Kt*Wt)[:, None]).T @ Ghat / np.pi
    # also the plain Gram from Plancherel as a check: (1/pi) int ghat^2 = int g^2
    Gp = (Ghat*Wt[:, None]).T @ Ghat / np.pi
    P = null_space(m0[None, :])                            # pole-free subspace
    lam = eigh(P.T @ Q @ P, P.T @ G @ P, eigvals_only=True)
    lam_all = eigh(Q, G, eigvals_only=True)
    print("N=%-3d plancherel err=%.1e  min eig pole-free=% .6e  next=% .4e   all windows: neg count=%d min=% .4e" % (N, abs(Gp - G).max()/abs(G).max(), lam[0], lam[1], (lam_all < 0).sum(), lam_all[0]))
