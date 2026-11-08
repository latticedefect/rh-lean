import numpy as np
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
l2 = float(mlog(2)); c2 = np.sqrt(2)*l2; k0 = float(psi(0, mp.mpf(1)/4) - mlog(mpi))
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
def kJ(t, J):
    aj = 2*np.arange(J) + 0.5
    return k0 + np.sum(2/aj - 2*aj/(aj**2 + t**2))
def bw(t, d, p): return 1/(1 + (t/d)**(2*p))
for (J, d, p, c) in [(50, 35, 6, 1.4), (200, 60, 10, 1.8)]:
    worst = (-1, None)
    for t in np.linspace(0, 200, 4001):
        W = bw(t, d, p)
        A = kJ(t, J)*W + c*(1 - W)
        v = A - kfun(t)          # arch part only; the prime part is exactly below K2's
        if v > worst[0]: worst = (v, t)
    print("J=%d d=%g p=%d c=%g: max (A - k) = %.3e at tau = %.2f  (exact k)" % (J, d, p, c, worst[0], worst[1]))
