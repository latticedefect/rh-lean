"""
mu_gen.py (2026-09-27)
Literals for RHClose/CertifiedMu.lean: floored harmonic head H_400 at scale 2^100, log(25/16) artanh bounds
(x = 9/41, 20 terms), gamma window tLow(400) <= gamma <= sUp(400), Dval(0,1), Derr(0,1) (engine_mirror), and the
resulting window for mu = -gamma - pi/2 - 3 log 2 - log pi - D(0) - sqrt2 log 2. Checked against mpmath.
"""
from fractions import Fraction as F
import json, mpmath as mp
import engine_mirror as e
mp.mp.dps = 60
SH = 2 ** 100; n = 400
hsum = sum(SH // k for k in range(1, n + 1))
Hlo = F(hsum, SH); Hhi = F(hsum + n, SH)
def art(x, m): return 2 * sum(F(1, 2 * k + 1) * x ** (2 * k + 1) for k in range(m))
def tail(x, m): return F(2, 2 * m + 1) * x ** (2 * m + 1) / (1 - x ** 2)
x = F(9, 41); m = 20
L25lo = art(x, m); L25hi = L25lo + tail(x, m)
l2lo = F(693147180559945309417231, 10 ** 24); l2hi = F(693147180559945309417233, 10 ** 24)
log400lo = 8 * l2lo + L25lo; log400hi = 8 * l2hi + L25hi
nn = F(n)
sUp_hi = Hhi - log400lo - 1 / (2 * nn) + 1 / (12 * nn ** 2)
tLow_lo = Hlo - log400hi - 1 / (2 * nn) + 1 / (12 * nn ** 2) - 1 / (120 * nn ** 4)
g = mp.euler
print("gamma window width", float(sUp_hi - tLow_lo), "contains", mp.mpf(tLow_lo.numerator) / tLow_lo.denominator <= g <= mp.mpf(sUp_hi.numerator) / sUp_hi.denominator)
S = 2 ** 200
Dv, De = e.Dval(0, 1), e.Derr(0, 1)
print("Dval(0,1)", Dv, "Derr(0,1)", De, "D(0) ~", float(F(Dv, S)))
json.dump({"hsum": str(hsum), "Dval01": str(Dv), "Derr01": str(De),
           "gamma_lo": [str(tLow_lo.numerator), str(tLow_lo.denominator)],
           "gamma_hi": [str(sUp_hi.numerator), str(sUp_hi.denominator)]}, open("mu_gen.json", "w"), indent=1)
# mu window with pi (20 digits), log pi (1.144729885849400..401), sqrt2 (17 digits)
pilo = F(314159265358979323846, 10 ** 20); pihi = F(314159265358979323847, 10 ** 20)
lpilo = F(1144729885849400, 10 ** 15); lpihi = F(1144729885849401, 10 ** 15)
s2lo = F(141421356237309504, 10 ** 17); s2hi = F(141421356237309505, 10 ** 17)
D0lo = F(Dv - De, S); D0hi = F(Dv + De, S)
mulo = -sUp_hi - pihi / 2 - 3 * l2hi - lpihi - D0hi - s2hi * l2hi
muhi = -tLow_lo - pilo / 2 - 3 * l2lo - lpilo - D0lo - s2lo * l2lo
mu = mp.re(mp.digamma(mp.mpf(1) / 4 + 45j / 2)) - mp.log(mp.pi) - mp.sqrt(2) * mp.log(2)
print("mu window", float(mulo), float(muhi), "width", float(muhi - mulo), "contains", mp.mpf(mulo.numerator) / mulo.denominator <= mu <= mp.mpf(muhi.numerator) / muhi.denominator)
