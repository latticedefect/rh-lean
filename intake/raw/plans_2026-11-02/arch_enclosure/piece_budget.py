#!/usr/bin/env python3
"""arch_enclosure: how many Taylor pieces (in v = tau^2/4, degree p-1 about each centre) does a polynomial minorant need?
Remainder (Lagrange, f^{(p)} has the sign (-1)^{p+1} and |f^{(p)}| decreases in v):
   |R| <= h^p * S_p(v_lo),  S_p(v) = sum_{n>=0} A_n/(A_n^2+v)^{p+1},  piece [v0-h, v0+h], v_lo = v0-h.
Greedy cover of v in [0, 506.25] (tau in [0,45]).  Stdlib only; S_p by direct sum to 4000 terms + integral tail."""
import math

def S(p, v):
    s = 0.0
    for n in range(4000):
        A = n + 0.25
        s += A / (A * A + v) ** (p + 1)
    # integral tail from 4000 (p>=1): int x/(x^2+v)^(p+1) dx = 1/(2p (x^2+v)^p)
    s += 1.0 / (2 * p * (4000.0 ** 2 + v) ** p)
    return s

def cover(p, tol, vmax=506.25):
    v = 0.0
    n = 0
    while v < vmax:
        # largest h with a piece [v, v+2h] (centre v+h) meeting the tolerance
        lo, hi = 0.0, vmax
        for _ in range(60):
            h = (lo + hi) / 2
            if h ** p * S(p, v) <= tol and h < (v + h) + 0.0625:
                lo = h
            else:
                hi = h
        v += 2 * lo
        n += 1
        if n > 400:
            return None
    return n

if __name__ == "__main__":
    for tol in (3.2e-11, 5e-10):
        print(f"tolerance {tol:.1e}")
        for p in (6, 10, 14, 18, 24, 30):
            print(f"   degree {p-1:2d}: pieces = {cover(p, tol)}")
