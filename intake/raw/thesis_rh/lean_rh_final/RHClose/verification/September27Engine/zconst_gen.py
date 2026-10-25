"""
zconst_gen.py (2026-09-27)
Literal bounds for Z_j(500) = sum_{k>=0} (k+500+1/4)^{-j}, j = 3,5,...,13, at scale 2^200: head k < L_j as floors
zHead = sum floor(2^200 * 4^j / (4k+2001)^j), tail Z_j(500+L_j) by HurwitzTail.zTail_bounds (first order) or
zTail_three_bounds (j = 3). Zlo = zHead + floor(2^200*lo), Zhi = zHead + L + ceil(2^200*hi).
"""
from fractions import Fraction as F
import mpmath as mp
mp.mp.dps = 80
p = 200; S = 2 ** p; N = 500
Ls = {3: 60000, 5: 24000, 7: 2700, 9: 700, 11: 100, 13: 0}
def zHead(j, L):
    return sum((S * 4 ** j) // (4 * k + 4 * N + 1) ** j for k in range(L))
def floorF(q): return q.numerator * S // q.denominator
def ceilF(q): return -((-q.numerator * S) // q.denominator)
out = {}
for j, L in Ls.items():
    M = N + L; m = j - 1
    if j == 3:
        u = F(M) + F(1, 4)
        lo = 1 / (2 * u ** 2) + 1 / (2 * u ** 3); hi = 1 / (2 * (u - F(1, 2)) ** 2)
    else:
        lo = F(1) / (m * (F(M) + F(1, 4)) ** m); hi = F(1) / (m * (F(M) - F(3, 4)) ** m)
    h = zHead(j, L)
    Zlo = h + floorF(lo); Zhi = h + L + ceilF(hi)
    z = mp.zeta(j, N + mp.mpf(1) / 4)
    ok = mp.mpf(Zlo) / S <= z <= mp.mpf(Zhi) / S
    width = mp.mpf(Zhi - Zlo) / S
    C = mp.mpf(45) / 2
    print(f"j={j} L={L} zHead={h} Zlo={Zlo} Zhi={Zhi} width={mp.nstr(width, 4)} C^(j-1)*width={mp.nstr(C**(j-1)*width, 4)} contains={ok}")
    out[j] = (L, h, Zlo, Zhi)
import json
json.dump({str(k): [str(x) for x in v] for k, v in out.items()}, open("zconst.json", "w"), indent=1)
