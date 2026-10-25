# Inertia of OpenAI's exceptional archimedean kernel K(x,y) = Uhat(T/(xy)), x,y in supp W = [1,2].
# Question for PaymentPhoton.paid_nonneg: does K have ONE positive direction (then a one-line photon payment can cover it)?
import numpy as np
from scipy.special import j0
from scipy.integrate import quad
def expf(t): return np.exp(-1/t) if t > 0 else 0.0
def ST(t):
    d = expf(t)+expf(1-t)
    return expf(t)/d if d > 0 else 0.0
a, b = 1.0, 2.0
def U(s): return ST(4*s/a - 1)*ST(2 - s/(2*b))
def Uhat(t):
    rho = np.sqrt(t)
    val, _ = quad(lambda s: U(s)*j0(2*np.pi*rho*np.sqrt(s)), a/4, 4*b, limit=500)
    return np.pi*val
xs = np.linspace(1.0, 2.0, 24)
for T in [0.02, 0.05, 0.1, 0.2, 0.5, 1.0, 2.0, 5.0, 10.0, 30.0, 100.0]:
    K = np.array([[Uhat(T/(x*y)) for y in xs] for x in xs]); K=(K+K.T)/2
    ev = np.linalg.eigvalsh(K); tol = 1e-9*max(abs(ev))
    npos = int((ev > tol).sum()); nneg = int((ev < -tol).sum())
    top = sorted(ev, key=abs, reverse=True)[:4]
    print(f"T={T:7.2f}  #pos={npos:2d} #neg={nneg:2d}  top |eig|: " + " ".join(f"{e: .3e}" for e in top), flush=True)
