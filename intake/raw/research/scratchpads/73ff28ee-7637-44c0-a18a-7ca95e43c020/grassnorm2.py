import numpy as np, mpmath as mp
from sympy import primerange
mp.mp.dps = 20
def chi(p):
    return 0 if p == 3 else (1 if p % 3 == 1 else -1)
y = np.linspace(-6, 6, 24001); dy = y[1]-y[0]; w = np.exp(-y**2); W = w.sum()*dy
sigmas = [0.5, 0.55, 0.6, 0.75]
# true values: window mean of |1/L(sigma+iy, chi_-3)|^2 (L via Hurwitz zeta)
def L(s): return (mp.zeta(s, mp.mpf(1)/3) - mp.zeta(s, mp.mpf(2)/3)) / mp.power(3, s)
yy = np.linspace(-6, 6, 1201); ww = np.exp(-yy**2)
for sg in sigmas:
    v = np.array([1/abs(complex(L(mp.mpc(sg, t))))**2 for t in yy])
    print(f"true  sigma={sg}: window mean |1/L|^2 = {(v*ww).sum()/ww.sum():.5f}", flush=True)
logV = {sg: np.zeros_like(y, dtype=complex) for sg in sigmas}
done = 0
for P in [10, 100, 1000, 10**4, 10**5, 10**6, 10**7]:
    ps = np.array([p for p in primerange(done+1, P+1) if p != 3], dtype=float)
    ch = np.array([chi(int(p)) for p in ps], dtype=float)
    for idx in np.array_split(np.arange(len(ps)), max(1, len(ps)//2000)):
        lp = np.log(ps[idx]); E = np.exp(-1j*np.outer(y, lp))
        for sg in sigmas:
            logV[sg] += np.log1p(-(ch[idx] * ps[idx]**(-sg)) * E).sum(axis=1)
    done = P
    row = "  ".join(f"s={sg}: {((np.exp(2*logV[sg].real))*w).sum()*dy/W:11.5f}" for sg in sigmas)
    print(f"P={P:>9}  {row}", flush=True)
