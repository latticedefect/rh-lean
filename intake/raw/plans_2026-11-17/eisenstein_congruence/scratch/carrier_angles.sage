# Quick test (H102), not a receipt. Run from the repository root:
#   sage intake/raw/plans_2026-11-17/eisenstein_congruence/scratch/carrier_angles.sage
# Does the Eisenstein-congruence carrier pick out forms whose Satake angles at 2 differ from the rest? The Brandt-sites
# doors (RH.BrandtSites.rh_of_brandtCert_sites) take any finite set of T_2 eigenvectors as sites; their product's zeros
# are the Satake angles (+-theta + 2 pi k)/sigma, theta = arccos(lambda / (2 sqrt 2)). If the carrier's angles spread like
# every other orbit's, selecting by the congruence gives the sites nothing the open input hconv could use.
# Sealed T_2 (c_q.B), carrier = the Q-irreducible factors of charpoly(B)/(x - 3) with f(3) = 0 mod some r | n_q.
import re
txt = open('Definitions/Def_RH_Tower_FillM8.lean').read()
pat = re.compile(r'def c(\d+) : BrandtCert (\d+) := ⟨mkMat \d+ (\[\[.*?\]\]),', re.S)
R = PolynomialRing(QQ, 'x'); x = R.gen()
car, rest = [], []
for mt in pat.finditer(txt):
    q = int(mt.group(1)); n = int(mt.group(2))
    if not (is_prime(q) and 11 <= q <= 293): continue
    rows = eval(mt.group(3))
    B = matrix(ZZ, n, n, lambda i, j: rows[i][j] if j < len(rows[i]) else 0)
    N = ((q - 1) / 12).numerator()
    cusp = R(B.charpoly('x') / (x - 3))
    for f, e in factor(cusp):
        carrier = any(ZZ(f(3)) % r == 0 for r in prime_divisors(N))
        th = [float(arccos(RR(l) / (2 * sqrt(2.0)))) for l in f.roots(RR, multiplicities=False)]
        (car if carrier else rest).extend(th * e)
print("angles: carrier %d, other orbits %d" % (len(car), len(rest)))
# two-sample Kolmogorov-Smirnov statistic and the 2-adic Plancherel (Kesten-McKay) law of the angle at 2
import bisect
def ecdf(a):
    a = sorted(a); return lambda t: bisect.bisect_right(a, t) / len(a)
Fc, Fr = ecdf(car), ecdf(rest)
grid = [k * pi.n() / 2000 for k in range(2001)]
D = max(abs(Fc(t) - Fr(t)) for t in grid)
ne = len(car) * len(rest) / (len(car) + len(rest))
print("two-sample KS D = %.4f, sqrt(n_eff) D = %.3f (5%% critical 1.358)" % (D, sqrt(ne) * D))
# Plancherel at p = 2: density (2/pi) sin^2 t * (p + 1) / ((p^(1/2) + p^(-1/2))^2 - 4 cos^2 t)
p = 2.0
dens = lambda t: (2 / pi.n()) * sin(t)^2 * (p + 1) / ((sqrt(p) + 1 / sqrt(p))^2 - 4 * cos(t)^2)
cum = [0.0]
for k in range(2000):
    a, b = grid[k], grid[k + 1]
    cum.append(cum[-1] + (b - a) * (dens(a) + 4 * dens((a + b) / 2) + dens(b)) / 6)
cum = [c / cum[-1] for c in cum]
for name, F, m in [("carrier", Fc, len(car)), ("other", Fr, len(rest))]:
    Dp = max(abs(F(grid[k]) - cum[k]) for k in range(2001))
    print("KS against the Plancherel law at 2, %-7s: D = %.4f, sqrt(n) D = %.3f" % (name, Dp, sqrt(m) * Dp))
