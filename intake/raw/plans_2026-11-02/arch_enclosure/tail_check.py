#!/usr/bin/env python3
"""arch_enclosure numerics (Tom: "yes deploy the archkernel enclosure").  Standard library only.

Checks the closed-form tail enclosure used in ArchEnclosure.lean against a high-precision reference.

  k(tau) = Re psi(1/4 + i tau/2) - log pi,   A_n = n + 1/4,  v = (tau/2)^2,  u = (45/2)^2.
  e_n(tau) = A_n/(A_n^2+v) - A_n/(A_n^2+u)  (>= 0 for 0 <= tau <= 45),   k(45) - k(tau) = sum_{n>=0} e_n(tau).
  S_m(N) = sum_{n>=N} rho_m(A_n) = 1/(2m prod_{i=-m}^{m-1}(A_N + i)),  rho_m(A) = 1/prod_{i=-m}^{m}(A+i).
  Z_{2m+1} = sum_{n>=N} A_n^{-(2m+1)}:  Z3 in [S1-S2, S1-S2+5 S3], Z5 in [S2-5 S3, S2], Z7 in [S3-14 S4, S3], Z9 in [0, S4].
  tail_N(v) = sum_{n>=N} e_n in
     [ w Z3lo - (u^2-v^2) Z5hi + (u^3-v^3) Z7lo - u^4 Z9hi ,  w Z3hi - (u^2-v^2) Z5lo + (u^3-v^3) Z7hi + v^4 Z9hi ],  w = u-v.
"""
import math, cmath
from fractions import Fraction as F

BERN = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510]

def re_digamma(z):
    acc = 0j
    w = z
    while abs(w) < 60:
        acc -= 1 / w
        w += 1
    s = cmath.log(w) - 1 / (2 * w)
    w2 = w * w
    p = w2
    for k, b in enumerate(BERN, start=1):
        s -= b / (2 * k * p)
        p *= w2
    return (s + acc).real

def kfun(tau):
    return re_digamma(0.25 + 0.5j * tau) - math.log(math.pi)

U = F(2025, 4)

def S(m, N):
    A = F(4 * N + 1, 4)
    p = F(1)
    for i in range(-m, m):
        p *= (A + i)
    return 1 / (2 * m * p)

def Zbounds(N):
    S1, S2, S3, S4 = (S(m, N) for m in (1, 2, 3, 4))
    return {3: (S1 - S2, S1 - S2 + 5 * S3), 5: (S2 - 5 * S3, S2), 7: (S3 - 14 * S4, S3), 9: (F(0), S4)}

def tail_bounds(N, v):
    Z = Zbounds(N)
    u = U
    w = u - v
    lo = w * Z[3][0] - (u**2 - v**2) * Z[5][1] + (u**3 - v**3) * Z[7][0] - u**4 * Z[9][1]
    hi = w * Z[3][1] - (u**2 - v**2) * Z[5][0] + (u**3 - v**3) * Z[7][1] + v**4 * Z[9][1]
    return lo, hi

def head(N, v):
    s = 0.0
    u = float(U)
    for n in range(N):
        A = n + 0.25
        s += A / (A * A + v) - A / (A * A + u)
    return s

if __name__ == "__main__":
    k45 = kfun(45.0)
    for N in (100, 300, 600, 1000, 2000):
        worst = 0.0
        ok = True
        for tau in (0.0, 0.5, 3.0, 10.0, 22.5, 40.0, 45.0):
            v = F(tau).limit_denominator(10**6) ** 2 / 4
            lo, hi = tail_bounds(N, v)
            worst = max(worst, float(hi - lo))
            tr = k45 - kfun(tau) - head(N, float(v))
            if not (float(lo) - 1e-13 <= tr <= float(hi) + 1e-13):
                ok = False
                print("  VIOLATION", N, tau, float(lo), tr, float(hi))
        print(f"N={N:5d}  max width over sample = {worst:.3e}   enclosure holds (to 1e-13 reference noise): {ok}")
