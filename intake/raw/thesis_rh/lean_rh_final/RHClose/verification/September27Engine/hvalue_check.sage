"""
hvalue_check.sage (2026-09-27)
hLo/hHi (engine_mirror.py, mirror of RHClose/HValue.lean, q = 192, J = 20) against h_i = 2a sum (a/2)^{2m}/(2m)! s_im
with exact s_im (mpmath, 60 digits), all i < 45.
"""
import mpmath as mp
from fractions import Fraction as F
import engine_mirror as e
mp.mp.dps = 60
a = mp.log(mp.mpf(299) / 100) / 2
S = mp.mpf(2) ** 200
worst_w = mp.mpf(0); ok = True
for i in range(45):
    def s(m): return sum(F(e.legNum(i, j), 2 ** (2 * i) * (2 * j + 2 * m + 1)) for j in range(i + 1))
    h = 2 * a * sum((a / 2) ** (2 * m) / mp.factorial(2 * m) * mp.mpf(s(m).numerator) / s(m).denominator for m in range(40))
    lo, hi = mp.mpf(e.hLo(192, i, 20)) / S, mp.mpf(e.hHi(192, i, 20)) / S
    ok = ok and lo <= h <= hi
    worst_w = max(worst_w, hi - lo)
    if i in (0, 1, 10, 44): print(i, mp.nstr(h, 22), mp.nstr(lo, 22), mp.nstr(hi, 22))
print("all inside", ok, "max width", mp.nstr(worst_w, 4))
