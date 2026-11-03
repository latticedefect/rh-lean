#!/usr/bin/python3
"""step7: dilated Gaussians h = e^{-pi a |x|^2} (qhat(u) = a^{-D/2} e^{-pi u / a}) and Gaussian x polynomial qhat = u^k e^{-pi u/a},
 for every rung: P_D = sum_v qhat(v)^2 and the Q-frame W_D = sum_rho |M_q(rho)|^2 (zero side; M_q(w) = Gamma(w+k) (pi/a)^{-(w+k)} a^{-D/2})."""
import sys, math, cmath
sys.path.insert(0, ".")
from fold_lib import *
out = open("step7_output.txt", "w")
def P_(*a):
    s = " ".join(str(x) for x in a); print(s); out.write(s + "\n"); out.flush()
P_("   D  k    a | P_D(h)           W_D(h) (zeros)    W/P")
for D in (1, 2, 4, 8, 16):
    r = r_table(D, 600) if D in (1, 8, 16) else r_table_fast(D, 600)
    pos = zero_positions(D)
    for k in (0, 1, 2):
        for a in (0.5, 1.0, 2.0, 4.0):
            beta = PI / a
            q = lambda u: (a ** (-D / 2.0) if k == 0 else 1.0) * u ** k * math.exp(-beta * u)
            Pv = sum(r[m] * q(m) ** 2 for m in range(0, 601))
            W = 0.0
            for w, _ in pos:
                M = cmath.exp(lgamma_c(w + k) - (w + k) * math.log(beta)) * (a ** (-D / 2.0) if k == 0 else 1.0)
                W += (1 if w.imag == 0 else 2) * abs(M) ** 2
            P_("  %2d  %d  %4.1f | %14.6e  %14.6e  %10.2e" % (D, k, a, Pv, W, W / Pv))
P_("(k = 0 has q(0) != 0: the Mellin transform has its pole at w = 0 inside the strip, so no explicit-formula check is attempted for k = 0; the zero sums above are direct sums.)")
