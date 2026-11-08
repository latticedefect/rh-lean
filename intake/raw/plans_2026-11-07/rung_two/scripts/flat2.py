import numpy as np
from numpy.polynomial.legendre import leggauss, Legendre
from scipy.linalg import eigh, null_space
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); a = L/2; l2 = float(mlog(2)); c2 = np.sqrt(2)*l2
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
xw, ww = leggauss(600); w = xw*a; wq = ww*a; u = xw
def minQt(t1, m1, N=20):
    B = np.array([Legendre.basis(2*k)(u) for k in range(N)])
    G = (B*wq) @ B.T; c = (B*wq) @ np.cosh(w/2)
    tau = np.linspace(0, t1, int(t1*200) + 1); dt = tau[1] - tau[0]
    Wt = np.full_like(tau, dt); Wt[0] = Wt[-1] = dt/2
    K2 = np.array([kfun(t) for t in tau]) - c2*np.cos(tau*l2)
    Gh = (np.cos(np.outer(tau, w))*wq) @ B.T
    Qt = (Gh*((K2 - m1)*Wt)[:, None]).T @ Gh/np.pi + m1*G
    P = null_space(c[None, :])
    return eigh(P.T @ Qt @ P, P.T @ G @ P, eigvals_only=True)[:2]
k45 = kfun(45)
print("k(45) =", k45, "  k(45) - sqrt2 log2 =", k45 - c2)
for t1, m1, lab in [(45, k45 - c2, "monotone: k(45)-2S"),
                    (45, np.log(45/(2*np.pi)) - 17/45 - c2, "17/tau bound"),
                    (50, np.log(50/(2*np.pi)) - 17/50 - c2, "17/tau bound"),
                    (100, np.log(100/(2*np.pi)) - 17/100 - c2, "17/tau bound")]:
    for N in [16, 24]:
        l = minQt(t1, m1, N)
        print("tau1=%-4d m1=%.4f (%-18s) N=%-3d min Qtilde = % .6e  next = %.4f" % (t1, m1, lab, N, l[0], l[1]), flush=True)
