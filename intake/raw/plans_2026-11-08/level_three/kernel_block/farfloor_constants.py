"""Rational constants of FarFloor.lean (intake helper; standard library only, exact Fractions).
Prints each constant FarFloor.lean states, rounded outward to the 10^-20 grid, and the lower bound they assemble to,
  mu >= -G - P/2 - 3*L2hi - (L3hi + LP3hi) + headLo + tailLoLo - CM2,
from mu = farFloor(7/2, 70) = k(70) - 2(log 2/sqrt 2 + log 3/sqrt 3), k(70) = k(0) + sum_n termK n 70,
k(0) = -gamma - pi/2 - 3 log 2 - log pi.
Usage: /usr/bin/python3 farfloor_constants.py"""
from fractions import Fraction as F
from math import isqrt, floor, ceil

D = 10 ** 20              # grid of the rounded constants
N = 2000                  # head length of sum_n termK n 70 (headQ_ge); the tail from tail_enclosure at N
K2, K32, KP = 17, 12, 6   # series lengths for log 2 (a = 1), log(3/2) (a = 2), log(P/3) (a = 3/(P-3))
NG = 1024                 # gamma <= g(NG), g(n) = H_n - log n - 1/(2n) + 1/(12 n^2)

def dn(q): return F(floor(q * D), D)
def up(q): return F(ceil(q * D), D)
def dec(q, digits=24):
    s = "-" if q < 0 else ""; q = abs(q); i = q.numerator // q.denominator
    r = (q - i) * 10 ** digits
    return f"{s}{i}.{r.numerator // r.denominator:0{digits}d}"

# log(1 + 1/a) = sum_k 2/(2k+1) x^(2k+1), x = 1/(2a+1); tail after K terms <= 2/(2K+1) x^(2K+1)/(1-x^2) (log_one_add_inv_le)
def series(x, K): return sum(F(2, 2 * k + 1) * x ** (2 * k + 1) for k in range(K))
def tail(x, K): return F(2, 2 * K + 1) * x ** (2 * K + 1) / (1 - x * x)

P = F(314159265358979323847, 10 ** 20)              # Real.pi_lt_d20
x2, x32, xP = F(1, 3), F(1, 5), (P - 3) / (P + 3)
L2lo = dn(series(x2, K2))
L2hi = up(series(x2, K2) + tail(x2, K2))
L3hi = up(L2hi + series(x32, K32) + tail(x32, K32))  # log 3 = log 2 + log(3/2)
LP3hi = up(series(xP, KP) + tail(xP, KP))           # log(P/3); log pi <= log P = log 3 + log(P/3)
Hup = up(sum(F(1, i) for i in range(1, NG + 1)))    # harmonic_1024_le
G = up(Hup - 10 * L2lo - F(1, 2 * NG) + F(1, 12 * NG * NG))   # gamma_le
r2, r3 = up(1 / F(isqrt(2 * D * D), D)), up(1 / F(isqrt(3 * D * D), D))   # 1/sqrt 2 <= r2, 1/sqrt 3 <= r3
assert 2 * r2 * r2 >= 1 and 3 * r3 * r3 >= 1
CM2 = up(2 * (L2hi * r2 + L3hi * r3))               # two_combMass_le

def termQ(n):
    b = F(4 * n + 1, 4)
    return 1 / b - b / (b * b + 1225)
headLo = dn(sum(termQ(n) for n in range(N)))        # headQ_ge
s0 = F(N) - F(19, 4)
Q1 = 1 / ((4 + s0) * (5 + s0)); Q2 = 1 / ((3 + s0) * (4 + s0) * (5 + s0) * (6 + s0))
Q3 = 1 / ((2 + s0) * (3 + s0) * (4 + s0) * (5 + s0) * (6 + s0) * (7 + s0))
Q4 = 1 / ((1 + s0) * (2 + s0) * (3 + s0) * (4 + s0) * (5 + s0) * (6 + s0) * (7 + s0) * (8 + s0))
u = F(1225)
tailLo = u * (Q1 / 2 - Q2 / 4) - u ** 2 * (Q2 / 4) + u ** 3 * (Q3 / 6 - 14 * (Q4 / 8)) - u ** 4 * (Q4 / 8)
tailLoLo = dn(tailLo)                               # tailLo_ge

mu_lo = -G - P / 2 - 3 * L2hi - (L3hi + LP3hi) + headLo + tailLoLo - CM2
target = F(161783327270, 10 ** 12)
for name, q in [("P", P), ("L2lo", L2lo), ("L2hi", L2hi), ("L3hi", L3hi), ("LP3hi", LP3hi), ("Hup", Hup), ("G", G),
                ("r2", r2), ("r3", r3), ("CM2", CM2), ("headLo", headLo), ("tailLoLo", tailLoLo)]:
    print(f"{name:9s} {dec(q)}   {q.numerator}/{q.denominator}")
# float cross-check of the tail: sum_{N <= n < 2*10^6} termK n 70 plus the leading term of the rest, 1225/(2 (2*10^6)^2)
tail_float = sum(1 / (n + 0.25) - (n + 0.25) / ((n + 0.25) ** 2 + 1225) for n in range(N, 2_000_000)) + 1225 / (2 * 2_000_000 ** 2)
print(f"tail (float) {tail_float:.15e}   minus tailLo {tail_float - float(tailLo):.2e}")
print(f"mu lower bound {dec(mu_lo)}")
print(f"target         {dec(target)}   margin {float(mu_lo - target):.4e}   (holds: {mu_lo >= target})")
