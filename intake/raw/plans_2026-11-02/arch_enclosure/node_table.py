#!/usr/bin/env python3
"""arch_enclosure: exact rational values of lowerQ/upperQ (the Lean `Rat'.lowerQ`, `Rat'.upperQ`, N = 1000) at nodes t,
printed as decimals, next to the double-precision reference k(t) - k(45)."""
import sys, time
from fractions import Fraction as F
from tail_check import kfun
N = 1000
u = F(2025, 4)

def Qm(m, s):
    p = F(1)
    for j in range(5 - m, 5 + m):
        p *= (j + s)
    return 1 / p

def head(t):
    v = (F(t) / 2) ** 2
    tot = F(0)
    for n in range(N):
        A = F(4 * n + 1, 4)
        tot += A / (A * A + v) - A / (A * A + u)
    return tot

def lowerupper(t):
    s0 = F(N) - F(19, 4)
    v = (F(t) / 2) ** 2
    Q1, Q2, Q3, Q4 = (Qm(m, s0) for m in (1, 2, 3, 4))
    lo = (u - v) * (Q1 / 2 - Q2 / 4) - (u**2 - v**2) * (Q2 / 4) + (u**3 - v**3) * (Q3 / 6 - 14 * (Q4 / 8)) - u**4 * (Q4 / 8)
    hi = (u - v) * (Q1 / 2 - Q2 / 4 + 5 * (Q3 / 6)) - (u**2 - v**2) * (Q2 / 4 - 5 * (Q3 / 6)) + (u**3 - v**3) * (Q3 / 6) + v**4 * (Q4 / 8)
    h = head(t)
    return -h - hi, -h - lo

if __name__ == "__main__":
    k45 = kfun(45.0)
    ts = [int(x) for x in sys.argv[1:]] or [0, 1, 5, 10, 20, 30, 40, 45]
    for t in ts:
        t0 = time.time()
        lo, hi = lowerupper(t)
        print(f"t={t:3d}  lowerK = {float(lo):.15f}  upperK = {float(hi):.15f}  width {float(hi-lo):.2e}  ref {kfun(float(t))-k45:.15f}  [{time.time()-t0:.1f}s]")
