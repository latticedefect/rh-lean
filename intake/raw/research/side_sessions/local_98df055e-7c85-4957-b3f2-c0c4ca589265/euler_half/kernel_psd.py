# Is OpenAI's exceptional-block archimedean kernel K(x,y) = Uhat(T/(x y)) positive semidefinite?
# U = lowGaussMajorant a b = lowOuterCutoff(a/2, 2b): U(s) = ST(4s/a - 1) * ST(2 - s/(2b)), ST = Mathlib smoothTransition.
# Uhat(t) = 2D Fourier of z -> U(|z|^2) at |xi| = sqrt(t) (constants/scaling of t irrelevant to PSD-ness):
#   F(rho) = pi * int_0^inf U(s) J0(2 pi rho sqrt(s)) ds.
import numpy as np
from scipy.special import j0
from scipy.integrate import quad
def expf(t): return np.exp(-1/t) if t > 0 else 0.0
def ST(t): return expf(t)/(expf(t)+expf(1-t)) if (expf(t)+expf(1-t))>0 else 0.0
a, b = 1.0, 2.0      # OpenAI's W support Icc 1 2 (F.complex_support)
def U(s): return ST(4*s/a - 1)*ST(2 - s/(2*b))
lo, hi = a/4, 4*b
def Uhat(t):
    rho = np.sqrt(t)
    val, _ = quad(lambda s: U(s)*j0(2*np.pi*rho*np.sqrt(s)), lo, hi, limit=400)
    return np.pi*val
xs = np.linspace(1.0, 2.0, 12)
for T in [0.0, 0.05, 0.2, 0.5, 1.0, 2.0, 5.0, 10.0, 30.0]:
    K = np.array([[Uhat(T/(x*y)) for y in xs] for x in xs])
    ev = np.linalg.eigvalsh((K+K.T)/2)
    print(f"T={T:6.2f}  min eig={ev[0]: .4e}  max eig={ev[-1]: .4e}  ratio={ev[0]/ev[-1]: .3e}", flush=True)
