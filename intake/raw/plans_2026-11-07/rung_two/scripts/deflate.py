import numpy as np
from numpy.polynomial.legendre import leggauss, Legendre
from scipy.linalg import eigh, null_space
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); l2 = float(mlog(2)); c2 = np.sqrt(2)*l2
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
xw, ww = leggauss(400); w = xw*L/2; wq = ww*L/2; u = 2*w/L
N = 24
B = np.array([(1 - u*u)**2 * Legendre.basis(2*k)(u) for k in range(N)])
G = (B*wq) @ B.T; m0 = (B*wq) @ np.exp(-w/2)
tau = np.concatenate([np.linspace(0, 60, 6001), np.linspace(60.01, 800, 30000)]); dt = np.diff(tau)
Wt = np.zeros_like(tau); Wt[:-1] += dt/2; Wt[1:] += dt/2
Gh = (np.cos(np.outer(tau, w))*wq) @ B.T
karr = np.array([kfun(t) for t in tau])
Qa = (Gh*(karr*Wt)[:, None]).T @ Gh/np.pi                       # archimedean part
Qp = (Gh*(np.cos(tau*l2)*Wt)[:, None]).T @ Gh/np.pi             # A_g(log 2) form
P = null_space(m0[None, :])
def lam(s):
    Q = Qa - s*c2*Qp
    return eigh(P.T @ Q @ P, P.T @ G @ P, eigvals_only=True)[:3]
for s in [0.0, 0.5, 0.9, 0.99, 0.999, 1.0, 1.001, 1.01, 1.05]:
    l = lam(s); print("prime-2 weight x %-6s  lambda_1 = % .6e   lambda_2 = %.4f   lambda_3 = %.4f" % (s, l[0], l[1], l[2]))
# where does lambda_1 cross zero?
lo, hi = 1.0, 1.2
for _ in range(50):
    mid = (lo + hi)/2
    if lam(mid)[0] > 0: lo = mid
    else: hi = mid
print("lambda_1 = 0 at prime-2 weight x %.6f (sqrt(2) log 2 x %.6f = %.6f)" % (lo, lo, lo*c2))
