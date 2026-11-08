import numpy as np
from numpy.polynomial.legendre import leggauss, Legendre
from scipy.linalg import eigh, null_space
from mpmath import mp, psi, mpc, log as mlog, pi as mpi, zetazero
mp.dps = 20
L = float(mlog(3)); l2 = float(mlog(2)); c2 = np.sqrt(2)*l2
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
xw, ww = leggauss(400); w = xw*L/2; wq = ww*L/2
N = 20; u = 2*w/L
B = np.array([(1 - u*u)**2 * Legendre.basis(2*k)(u) for k in range(N)])
G = (B*wq) @ B.T; m0 = (B*wq) @ np.exp(-w/2)
tau = np.concatenate([np.linspace(0, 60, 6001), np.linspace(60.01, 600, 20000)]); dt = np.diff(tau)
Kt = np.array([kfun(t) for t in tau]) - c2*np.cos(tau*l2)
Ghat = (np.cos(np.outer(tau, w))*wq) @ B.T
Wt = np.zeros_like(tau); Wt[:-1] += dt/2; Wt[1:] += dt/2
Q = (Ghat*(Kt*Wt)[:, None]).T @ Ghat / np.pi
P = null_space(m0[None, :]); lam, V = eigh(P.T @ Q @ P, P.T @ G @ P)
c = P @ V[:, 0]; print("lambda_min =", lam[0])
gh = Ghat @ c; t = tau[tau < 60]; g = gh[tau < 60]
zs = [t[i] - g[i]*(t[i+1]-t[i])/(g[i+1]-g[i]) for i in range(len(t)-1) if g[i]*g[i+1] < 0]
print("zeros of ghat (tau < 60):", ["%.4f" % z for z in zs])
print("zeta zeros gamma_k     :", ["%.4f" % float(zetazero(k).imag) for k in range(1, 12)])
