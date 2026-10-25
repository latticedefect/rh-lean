# The time-integrated exceptional shell kernel on OpenAI's admissible windows (2026-10-23).
#
# Lean: shellProfile_twoTime W v v' U T x y = W(x)x^{-1+iv} conj(W(y)y^{-1+iv'}) Û_τ(T/(xy)), Û = paperRadialFourier.
# After the time integral ∫∫ M(v) conj M(v') (M = mellin W0(iv)), Mellin inversion (Mathlib mellinInv_mellin_eq)
# gives K_T(x,y) ∝ F[U · W0(·/x) · conj W0(·/y)](T/(xy)); the majorant U is 1 on [1/2, 8] ⊇ supp, so it drops out.
# Radially, F[g](t) ∝ ∫ g(s) J0(c √(t s)) ds; c only rescales T. Operator on column data: D K_T D, D = W1(x)/x.
# OpenAI's window (exists_probe_window): any smooth w, supp ⊂ (1,2), 0 ≤ w ≤ 1, w(3/2) = 1; W0 = W1 = w.
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import j0

def st(t):
    f = lambda u: np.where(u > 0, np.exp(-1/np.maximum(u, 1e-300)), 0.0)
    return f(t)/(f(t)+f(1-t))

def w_bump(x):
    u = (x-1.5)/0.5
    return np.where(np.abs(u) < 1, np.exp(1-1/np.maximum(1-u*u, 1e-300)), 0.0)
def w_plateau(x):
    return st((x-1)/0.2)*st((2-x)/0.2)
def w_narrow(x):
    u = (x-1.5)/0.2
    return np.where(np.abs(u) < 1, np.exp(1-1/np.maximum(1-u*u, 1e-300)), 0.0)

gx, gw = leggauss(160)

def kernel(w, T, xs):
    n = len(xs); K = np.zeros((n, n))
    for i, x in enumerate(xs):
        for j in range(i, n):
            y = xs[j]
            lo, hi = max(x, y), min(2*x, 2*y)
            if hi <= lo: continue
            s = 0.5*(hi-lo)*gx + 0.5*(hi+lo)
            val = 0.5*(hi-lo)*np.sum(gw*w(s/x)*w(s/y)*j0(2*np.pi*np.sqrt(T*s/(x*y))))
            K[i, j] = K[j, i] = val
    return K

n = 64
xs = 1 + (np.arange(n)+0.5)/n
h = 1.0/n
for name, w in [("bump", w_bump), ("plateau", w_plateau), ("narrow", w_narrow)]:
    D = w(xs)/xs
    print(f"== window {name}", flush=True)
    for T in [0.0, 0.01, 0.1, 0.5, 1, 2, 5, 10, 30, 100, 300]:
        A = h*(D[:, None]*kernel(w, T, xs)*D[None, :])
        ev = np.linalg.eigvalsh(A)[::-1]
        m = np.abs(ev).max()
        pos = ev[ev > 0]
        tail = [pos[r:].sum()/m for r in (1, 2, 3, 5, 8)]
        print(f"T={T:6.2f} |max|={m:.2e} lam1/|max|={ev[0]/m:+.2f} min/|max|={ev[-1]/m:+.2e}  "
              f"#pos>1e-6={np.sum(ev>1e-6*m):2d} #neg<-1e-6={np.sum(ev<-1e-6*m):2d}  "
              f"pos tail beyond r=1,2,3,5,8: " + " ".join(f"{t:.1e}" for t in tail), flush=True)
