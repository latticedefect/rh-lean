# Tom's lead: does the exceptional archimedean kernel become positive after integrating over time v?
# Fixed time v (OpenAI's pointwise bound):  K_v(x,y)   = Uhat(T/(xy)),   Uhat(t) = pi * int U(s) J0(2 pi sqrt(t s)) ds
# Over time (Mellin inversion of mellin W0): K_time(x,y) = pi * int W0(s/x) W0(s/y) U(s) J0(2 pi sqrt(T s/(x y))) ds
# Complex time v -> v + i tau is a congruence (x^-tau phases): same inertia as K_v (Sylvester).
import numpy as np
from scipy.special import j0
from scipy.integrate import quad
def expf(t): return np.exp(-1/t) if t > 0 else 0.0
def ST(t):
    d = expf(t)+expf(1-t); return expf(t)/d if d > 0 else 0.0
a, b = 1.0, 2.0
def U(s): return ST(4*s/a - 1)*ST(2 - s/(2*b))          # OpenAI lowGaussMajorant(a,b), a=1, b=2
def W0(r): return expf((r-1)*(2-r)) if 1 < r < 2 else 0.0  # smooth bump on [1,2] (OpenAI F.W support Icc 1 2)
xs = np.linspace(1.0, 2.0, 16)
def Kv(T, x, y):
    rho = np.sqrt(T/(x*y)); return np.pi*quad(lambda s: U(s)*j0(2*np.pi*rho*np.sqrt(s)), a/4, 4*b, limit=400)[0]
def Kt(T, x, y):
    lo, hi = max(x, y), 2*min(x, y)      # W0(s/x) W0(s/y) needs s in (x,2x) ∩ (y,2y)
    if lo >= hi: return 0.0
    rho = np.sqrt(T/(x*y))
    return np.pi*quad(lambda s: W0(s/x)*W0(s/y)*U(s)*j0(2*np.pi*rho*np.sqrt(s)), lo, hi, limit=400)[0]
def inertia(M):
    M = (M+M.T)/2; ev = np.linalg.eigvalsh(M); tol = 1e-10*max(abs(ev))
    return int((ev>tol).sum()), int((ev<-tol).sum()), ev[0], ev[-1]
for T in [0.02, 0.1, 0.5, 1.0, 2.0, 5.0, 20.0]:
    p1,n1,lo1,hi1 = inertia(np.array([[Kv(T,x,y) for y in xs] for x in xs]))
    p2,n2,lo2,hi2 = inertia(np.array([[Kt(T,x,y) for y in xs] for x in xs]))
    print(f"T={T:6.2f} | fixed time: +{p1:2d}/-{n1:2d} min/max={lo1/hi1: .3e} | over time: +{p2:2d}/-{n2:2d} min/max={lo2/hi2: .3e}", flush=True)
