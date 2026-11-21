# Quick test (not a receipt): the integrality ("crystallographic") form of the Ramanujan bound at q = 2.
# T_2 on S_2(Gamma_0(p)) is an integer matrix; by Coleman-Edixhoven no eigenvalue is +-2 sqrt 2, so det(8 - T_2^2) is a nonzero
# integer and log|det(8 - T_2^2)| >= 0. The pencil used only Tr(8 - T_2^2) >= 0. As p grows the eigenvalues follow
# mu_2, the Kesten-McKay law of the 3-regular tree, density 3 sqrt(8 - t^2) / (2 pi (9 - t^2)) on [-2 sqrt 2, 2 sqrt 2].
# I = int log(8 - t^2) d mu_2: I > 0 makes the restriction weak (grows with the dimension), I = 0 makes it tight.
import numpy as np
from scipy.integrate import quad
q = 2.0; a = 2 * np.sqrt(q)
f = lambda t: (q + 1) * np.sqrt(4 * q - t * t) / (2 * np.pi * ((q + 1) ** 2 - t * t))
mass = quad(f, -a, a, limit=400)[0]
I = quad(lambda t: np.log(4 * q - t * t) * f(t), -a, a, limit=400)[0]
I_trace = quad(lambda t: (4 * q - t * t) * f(t), -a, a, limit=400)[0]
print(f"mu_2: mass = {mass:.12f}; I = int log(8 - t^2) dmu_2 = {I:.12f}; int (8 - t^2) dmu_2 = {I_trace:.12f}")
for qq in [2, 3, 5, 7]:
    aa = 2 * np.sqrt(qq)
    ff = lambda t, qq=qq: (qq + 1) * np.sqrt(4 * qq - t * t) / (2 * np.pi * ((qq + 1) ** 2 - t * t))
    Iq = quad(lambda t: np.log(4 * qq - t * t) * ff(t), -aa, aa, limit=400)[0]
    print(f"q = {qq}: int log(4q - t^2) dmu_q = {Iq:.12f},  log q = {np.log(qq):.12f},  ratio to log q = {Iq / np.log(qq):.9f}")
