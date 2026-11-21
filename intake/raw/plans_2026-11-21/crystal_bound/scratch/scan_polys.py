# Quick test (not a receipt): for integer polynomials P, the integrality restriction log|det P(T_2)| >= 0 (when no eigenvalue is
# a root) has main term dim * J(P), J(P) = int log|P(t)| d mu_2(t). Serre's equidistribution with integrality forces J(P) >= 0;
# J(P) = 0 would make the restriction tight. Scan monic and non-monic P of degree <= 4, coefficients in [-4, 4], for the least
# J(P)/deg. Roots inside [-2 sqrt 2, 2 sqrt 2] are allowed (log singularities are integrable).
import numpy as np, itertools
from numpy.polynomial import polynomial as Pn
q = 2.0; a = 2 * np.sqrt(q)
# Gauss-Chebyshev-type quadrature on t = a cos(theta): d mu_2 = (q+1) sqrt(4q - t^2)/(2 pi ((q+1)^2 - t^2)) dt
M = 200000
th = (np.arange(M) + 0.5) * np.pi / M
t = a * np.cos(th)
w = (q + 1) * (a * np.sin(th)) ** 2 / (2 * np.pi * ((q + 1) ** 2 - t * t)) * (np.pi / M)    # dt = a sin(theta) dtheta
print(f"quadrature mass {w.sum():.10f}")
def J(c):                   # c[0] + c[1] t + ...
    v = np.abs(Pn.polyval(t, c))
    with np.errstate(divide='ignore'):
        return float(np.sum(w * np.log(v)))
best = []
for deg in range(1, 5):
    for c in itertools.product(range(-4, 5), repeat=deg):
        for lead in range(1, 5):
            coef = list(c) + [lead]
            if all(x == 0 for x in c) and deg > 1: continue
            val = J(np.array(coef, dtype=float))
            best.append((val / deg, val, deg, coef))
best.sort(key=lambda r: r[0])
print("least J(P)/deg (coefficients c0, c1, ..., leading):")
for r in best[:15]:
    print(f"  J/deg = {r[0]:+.6f}  J = {r[1]:+.6f}  deg {r[2]}  P = {r[3]}")
for name, coef in [('t', [0, 1]), ('t^2 - 2', [-2, 0, 1]), ('t^2 - 8', [-8, 0, 1]), ('t^2 - t - 1', [-1, -1, 1]), ('t - 1', [-1, 1]), ('t^2 - 3', [-3, 0, 1])]:
    print(f"  J({name}) = {J(np.array(coef, dtype=float)):+.6f}")
