# neighbour_exchange_coupling (2026-12-13). Tom: "Neighbour exchange is coupling, compression is time dilaration and not
# violating lorentz". Rule (stated before the run): in the rank-16 genus {E8+E8, D16+} the coupling is the equilibrium
# one-way exchange flux of the gluing walk at p: pi_E * (b / N), with b, c the off-diagonal neighbour counts, N the degree
# (photon count), pi the mass weights (pi_E = c/(b+c) by reciprocity). Equivalently flux = pi_E pi_D * gap / N, gap = b + c.
from fractions import Fraction as F
from math import factorial
autE = 2 * 696729600 ** 2                 # |Aut(E8 + E8)| = 2 |W(E8)|^2
autD = 2 ** 15 * factorial(16)            # |Aut(D16+)| = |W(D16)|
r = F(autD, autE)                         # c / b by reciprocity n(E,D)|Aut D| = n(D,E)|Aut E|
piE, piD = r / (1 + r), 1 / (1 + r)       # mass weights 1/|Aut|, normalised
tau = {2: -24, 3: 252, 5: 4830, 7: -16744, 11: 534612, 13: -577738}
def N(p): return sum(p ** j for j in range(15)) + p ** 7
def gap(p): return (1 + p + p * p + p ** 3) * (1 + p ** 11 - tau[p])
print(f"r = |Aut D16+|/|Aut E8+E8| = {float(r):.6f}  (12870/18225 = {12870/18225:.6f}, measured at p = 2)")
print(f"pi_E = {float(piE):.6f}, pi_D = {float(piD):.6f}, pi_E*pi_D = {float(piE*piD):.6f}")
assert gap(2) == 31095 and N(2) == 32895 and F(12870, 18225) == r
for p in [2, 3, 5, 7, 11, 13]:
    b = gap(p) / (1 + r); c = r * b
    flux = piE * b / N(p)
    print(f"p = {p:2d}: gap = {gap(p)}, N = {N(p)}, one-way flux = {float(flux):.6f}, two-way = {float(2*flux):.6f}")
print("limit p -> infinity: pi_E*pi_D =", float(piE * piD))
print("measured sin^2 theta_W: low energy 0.23867 +- 0.00016; Z pole (MS-bar) 0.23122 +- 0.00003; on-shell 0.22321")
for p, ref, err, name in [(2, 0.23122, 0.00003, "Z pole"), (3, 0.23867, 0.00016, "low energy")]:
    f = float(piE * (gap(p) / (1 + r)) / N(p)); print(f"  p = {p} vs {name}: {f - ref:+.6f} = {(f - ref)/err:+.1f} sigma")
