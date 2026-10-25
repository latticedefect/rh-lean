"""
panel_budget_lean.sage (2026-09-27)
Remainder term of PanelQuadrature.panel_error summed over 120 panels of half-width 3/16 on [0,45], divided by pi,
with IntegrandBounds.BF exactly as defined in Lean: BF k = sum_j C(k,j) (121/100)(11/10)^j Mb(k-j),
Mb 0 = 15/2, Mb c = c!(4^{c+1}+2)/2^c + (26/25)(7/10)^c. Gauss-Legendre nodes (40 digits).
"""
import mpmath as mp
from fractions import Fraction as F
from math import comb, factorial
mp.mp.dps = 40
def Mb(c): return F(15, 2) if c == 0 else F(factorial(c) * (4 ** (c + 1) + 2), 2 ** c) + F(26, 25) * F(7, 10) ** c
def BF(k): return sum(comb(k, j) * F(121, 100) * F(11, 10) ** j * Mb(k - j) for j in range(k + 1))
def legP(n, x):
    p0, p1 = mp.mpf(1), x
    for m in range(1, n):
        p0, p1 = p1, ((2*m+1)*x*p1 - m*p0)/(m+1)
    return p1, n*(x*p1 - p0)/(x*x - 1)
def gauss(n):
    xs, ws = [], []
    for j in range(n):
        x = mp.cos(mp.pi*(j+mp.mpf(3)/4)/(n+mp.mpf(1)/2))
        for _ in range(100):
            p, dp = legP(n, x); dx = p/dp; x -= dx
            if abs(dx) < mp.mpf(10)**-38: break
        p, dp = legP(n, x); xs.append(x); ws.append(2/((1-x*x)*dp*dp))
    return xs, ws
for (r, n) in [(F(3, 16), 16), (F(3, 16), 18), (F(3, 16), 20), (F(1, 8), 12), (F(1, 8), 14)]:
    D = 2 * n - 1; panels = int(F(45) / (2 * r))
    xs, ws = gauss(n)
    Ssum = sum(abs(w) * abs(x) ** (D + 1) for x, w in zip(xs, ws))
    rem = mp.mpf(BF(D + 1).numerator) / BF(D + 1).denominator * mp.mpf(r.numerator) ** (D + 2) / mp.mpf(r.denominator) ** (D + 2) / mp.factorial(D + 1) * (mp.mpf(2) / (D + 2) + Ssum)
    print(f"r={r} n={n} D={D} panels={panels} nodes={panels*n} BF(D+1)={mp.nstr(mp.mpf(BF(D+1).numerator)/BF(D+1).denominator, 5)} total/pi={mp.nstr(panels*rem/mp.pi, 4)}")
