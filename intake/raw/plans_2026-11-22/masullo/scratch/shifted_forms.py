# Quick test (masullo, issue #7279 / ERRATA I210): the inhomogeneous condition
#   |1 - xi * exp(-2 pi i m log5/log9)| >= c (1+|m|)^(-d)   for all m in Z,
# with xi = ((2+i)/sqrt5)^(-4), the F = Q(i) example (places over 3 and 5, angular component (z/|z|)^4).
# |1 - xi e^{-2 pi i m theta}| = 2 sin(pi ||m theta - beta||), theta = log5/log9, beta = arg(xi)/(2 pi).
# Record minima of ||m theta - beta|| for 1 <= |m| <= MMAX, computed exactly in 64-bit fixed point
# (frac(m theta) = m*T mod 2^64 / 2^64 with T = round(theta 2^64); truncation error <= m 2^-65).
# Usage: sage -python intake/raw/plans_2026-11-22/masullo/scratch/shifted_forms.py [MMAX]
import sys
import numpy as np
import mpmath as mp

mp.mp.dps = 50
theta = mp.log(5) / mp.log(9)
xi = ((2 + 1j * mp.mpf(1)) / mp.sqrt(5)) ** -4
beta = mp.arg(mp.mpc(xi)) / (2 * mp.pi)
TWO64 = mp.mpf(2) ** 64
T = np.uint64(int(mp.nint((theta - mp.floor(theta)) * TWO64)) % 2**64)
MMAX = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**9
CH = 10**7

print("theta = log5/log9 =", mp.nstr(theta, 30))
print("xi =", mp.nstr(mp.mpc(xi), 20), " (= (-7-24i)/25)")
print("beta = arg(xi)/2pi =", mp.nstr(beta, 30))
print("MMAX =", MMAX, " truncation error <=", float(MMAX) * 2.0**-65)


def records(sign):
    """Record minima of ||sign*m*theta - beta|| over 1 <= m <= MMAX."""
    B = np.uint64(int(mp.nint((sign * beta - mp.floor(sign * beta)) * TWO64)) % 2**64)
    best = 1.0
    out = []
    for start in range(1, MMAX + 1, CH):
        m = np.arange(start, min(start + CH, MMAX + 1), dtype=np.uint64)
        x = (m * T - B)  # wraps mod 2^64: frac(m theta - sign*beta) in units 2^-64 (for sign = +1)
        d = np.minimum(x, np.uint64(0) - x).astype(np.float64) / 2.0**64
        # running minima inside the chunk
        run = np.minimum.accumulate(d)
        idx = np.nonzero((run < best) & (np.r_[True, run[1:] < run[:-1]]))[0]
        for i in idx:
            if d[i] < best:
                best = d[i]
                out.append((int(m[i]), best))
    return out


for sign, label in ((1, "m > 0"), (-1, "m < 0 (||m theta + beta||)")):
    print("\n== record minima,", label)
    print("%12s %14s %10s %8s" % ("|m|", "||m th - b||", "|m|*dist", "exponent"))
    for m, dist in records(sign):
        e = mp.log(1 / dist) / mp.log(m) if m > 1 else float("nan")
        print("%12d %14.6e %10.4f %8.4f" % (m, dist, m * dist, float(e)))
