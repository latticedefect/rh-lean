import numpy as np, mpmath as mp
from sympy import primerange
mp.mp.dps = 25
y = np.linspace(-6, 6, 6001); dy = y[1]-y[0]; w = np.exp(-y**2); W = w.sum()*dy
sigmas = [0.5, 0.55, 0.6, 0.75]
yy = np.linspace(-6, 6, 1201); ww = np.exp(-yy**2)
for sg in sigmas:
    v = np.array([1/abs(complex(mp.zeta(mp.mpc(sg, t))))**2 for t in yy])
    print(f"true  sigma={sg}: window mean |1/zeta|^2 = {(v*ww).sum()/ww.sum():.5f}", flush=True)
logV = {sg: np.zeros_like(y, dtype=complex) for sg in sigmas}
done = 0
for P in [10, 100, 1000, 10**4, 10**5, 10**6, 10**7]:
    ps = np.array(list(primerange(done+1, P+1)), dtype=float)
    for idx in np.array_split(np.arange(len(ps)), max(1, len(ps)//2000)):
        lp = np.log(ps[idx]); E = np.exp(-1j*np.outer(y, lp))
        for sg in sigmas:
            logV[sg] += np.log1p(-(ps[idx]**(-sg)) * E).sum(axis=1)
    done = P
    out = []
    for sg in sigmas:
        L = mp.log(P)
        ct = np.array([complex(mp.ei((1 - mp.mpc(sg, t)) * L)) for t in y])   # li(P^{1-s}) = Ei((1-s) log P)
        R2 = np.exp(2*(logV[sg] + ct).real)
        out.append(f"s={sg}: raw {np.log10((np.exp(2*logV[sg].real)*w).sum()*dy/W):7.2f}(log10)  Ward {(R2*w).sum()*dy/W:10.5f}")
    print(f"P={P:>9}  " + "  ".join(out), flush=True)
