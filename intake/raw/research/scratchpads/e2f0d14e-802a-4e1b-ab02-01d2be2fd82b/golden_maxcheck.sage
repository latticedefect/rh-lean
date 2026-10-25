import numpy as np
from scipy.optimize import minimize
r5 = float(sqrt(5)); phi = (1 + r5)/2
def make(al, cM, c):
    def E(s0, dd, xx):
        ell = 4*(11/12 - s0); lx = (1 - ell - 1/8)/2; h = 1 + ell - lx; C0 = -1 + lx/2 - 1/96 + h; cd = (3 - 4*lx - 1/4)/2
        a1 = 1 - 2*cM*xx; s1 = 2 - 4*c*xx; D = a1 + s1; P = a1*s1; J = (al - dd)*D + dd*P
        R = np.where(dd < al, 1 - dd + (al - dd)*dd*P/(2*J), 1 - dd)
        return C0 + cd*dd + ell*xx*dd - h*(1 - R)
    return E
dd, xx = np.meshgrid(np.linspace(1/50, 5/6, 1601), np.linspace(0, 0.5, 801))
def maxE(E, s0):
    Z = E(s0, dd, xx); i = np.unravel_index(np.argmax(Z), Z.shape)
    f = lambda v: -float(E(s0, np.clip(v[0], 1/50, 5/6), np.clip(v[1], 0, 0.5)))
    r = minimize(f, [dd[i], xx[i]], method='Nelder-Mead', options=dict(xatol=1e-13, fatol=1e-16, maxiter=4000))
    return -r.fun, np.clip(r.x[0], 1/50, 5/6), np.clip(r.x[1], 0, 0.5)
for name, inp, cands in [("OpenAI", (5/6, 0.5, 2/9), [1679/1920, 0.870924213623864, 0.875225014830712]),
                         ("golden", (phi/2, 1/phi, 2/9), [1009/1152 - r5/384, 0.871298192591782, 0.873993452206893])]:
    E = make(*inp)
    lo, hi = 0.86, 0.88
    for _ in range(50):
        m = (lo + hi)/2
        if maxE(E, m)[0] <= 0: hi = m
        else: lo = m
    v, dstar, xstar = maxE(E, hi)
    print(f"{name}: margin-0 boundary (numerical max) = {hi:.12f} at delta={dstar:.6f}, x={xstar:.6f}")
    for cnd in cands:
        print(f"    candidate {float(cnd):.12f}  diff {float(cnd) - hi:+.2e}")
    print(f"    at 7/8: max E = {maxE(E, 0.875)[0]:+.3e}   (OpenAI needs <= -1.112e-04)")
