"""Quick test (Tom, 2026-12-12: "Test it"): does OpenAI's prime excess, read through Frobenius = Hecke, break the record's
Ramanujan bound at every level?

A hypothetical zero rho = 1/2 + d + i*g of zeta, d > 0. Three channels:
 (1) finite levels: the cusp Hecke eigenvalues at level p are those of weight-2 forms of level p; Ramanujan |a| <= 2 sqrt q
     holds (RH.FLTRamanujan.Levels.ramanujan_every_level). They do not involve rho at all: nothing to compute.
 (2) zeta's level (the light cone / deficit at q): lam = q^rho + q^(1-rho); RH.LightCone.re_half_iff_confined (proved):
     Re rho = 1/2 iff lam real and lam^2 <= 4q. The deficit door's sign is 4q - |lam|^2 = 4q (sin^2(g L) - sinh^2(d L)),
     L = log q. We list the first prime q where it is negative, and |Im lam| at q = 2.
 (3) their prime excess (Primes/Scale.lean, Primes/Excess.lean): scales X = m^2 b^100, m = b^J, J >= 100000, excess threshold
     b/m = X^(-1/2) b^51 over a main term of size 1. The zero's explicit-formula term has relative size ~ X^(d - 1/2);
     it clears the threshold when X^d > b^51 |rho|, i.e. at the least admissible J it does for d > 51 / (2J + 100).
"""
import math

def primes(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

P = primes(10 ** 6)
for g in (14.134725, 21.022040, 25.010858):
    for d in (0.25, 0.1, 0.01, 0.001):
        first = next((q for q in P if math.sin(g * math.log(q)) ** 2 < math.sinh(d * math.log(q)) ** 2), None)
        L2 = math.log(2)
        im2 = (2 ** (0.5 + d) - 2 ** (0.5 - d)) * math.sin(g * L2)
        print(f"g={g:9.6f} d={d:6.3f}  first prime with negative deficit: {first}   |Im lam(2)| = {abs(im2):.3e}")
J = 100000
for b in (2, 10):
    logX = (2 * J + 100) * math.log10(b)
    print(f"their least scale at b={b}, J={J}: log10 X = {logX:.0f}; excess clears for d > {51 / (2 * J + 100):.2e}")
