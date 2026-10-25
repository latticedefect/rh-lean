"""
118_annihilator_mock_theta_bench.sage — 2026-07-02

Computes, dps 30:
  A. d0(x) = sin(pi x^2)/sinh(pi x): Fourier check d_hat(xi) = -i d0(xi)
     via the odd-function sine transform, at xi in {0.3, 0.7, 1.234, sqrt2, 2.1};
     node values d0(sqrt n) for n = 1..8.
  B. partial-fraction identity sum_{n in Z} (-1)^n/(pi(x^2+n^2)) = 1/(x sinh(pi x))
     at x in {0.37, 1.1, 2.6}.
  C. Kronecker-Hurwitz: sum_{t^2 <= 4n} H(4n - t^2) = 2 sigma_1(n) - lambda(n),
     lambda(n) = sum_{d|n} min(d, n/d); H = Hurwitz class number
     (pari qfbhclassno; H(0) = -1/12), exact in QQ, n = 1..60.
  D. data: the 7 roots of the x=5 minimizer transform (receipt 116) vs Gram
     points (siegeltheta(g_n) = (n-1)*pi) and vs the 2 pi/L comb; distances.

Output: _out/118_annihilator_mock_theta_bench.json
"""

import json, os
from mpmath import mp, mpf, pi as mpi, sin as msin, sinh as msinh, \
    sqrt as msqrt, exp as mexp, siegeltheta, findroot

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
receipt = {"script": 118, "date": "2026-07-02", "checks": {}}
mp.dps = 30

def d0(x):
    if abs(x) < mpf("1e-25"):
        return mpf(0)
    return msin(mpi * x * x) / msinh(mpi * x)

# ---------- A. Fourier eigen-property ----------
def d0_hat_via_sine(xi):
    # d0 odd => hat d0(xi) = -2i int_0^inf d0(x) sin(2 pi x xi) dx ; return the
    # real coefficient c(xi) with hat d0 = -i * c(xi); claim c(xi) = d0(xi)
    f = lambda x: d0(x) * msin(2 * mpi * x * xi)
    return 2 * mp.quad(f, [0, 1, 2, 4, 8, 16, 30])

A_rows = {}
for xi in [mpf("0.3"), mpf("0.7"), mpf("1.234"), msqrt(2), mpf("2.1")]:
    lhs = d0_hat_via_sine(xi)
    rhs = d0(xi)
    A_rows[mp.nstr(xi, 8)] = {"sine_transform": mp.nstr(lhs, 15),
                              "d0": mp.nstr(rhs, 15),
                              "abs_dev": mp.nstr(abs(lhs - rhs), 4)}
    print("A xi=%-10s dev = %s" % (mp.nstr(xi, 6), A_rows[mp.nstr(xi, 8)]["abs_dev"]))
receipt["checks"]["A_fourier_eigen"] = A_rows
receipt["checks"]["A_nodes"] = {str(n): mp.nstr(d0(msqrt(n)), 4) for n in range(1, 9)}
print("A d0(sqrt n), n=1..8:", [receipt["checks"]["A_nodes"][str(n)] for n in range(1, 9)])

# ---------- B. partial fractions ----------
B_rows = {}
for x in [mpf("0.37"), mpf("1.1"), mpf("2.6")]:
    s = 1 / (mpi * x * x)
    n = 1
    while n < 4000:
        t = 2 * ((-1) ** n) * (x * x - n * n) / (mpi * (x * x + n * n) * (x * x - n * n))
        # simple alternating sum with pairing for convergence: use direct partial sums
        n += 1
    # direct high-precision evaluation via mpmath nsum
    s = mp.nsum(lambda k: ((-1) ** k) / (mpi * (x * x + k * k)), [-mp.inf, mp.inf])
    rhs = 1 / (x * msinh(mpi * x))
    B_rows[mp.nstr(x, 6)] = {"sum": mp.nstr(s, 15), "closed": mp.nstr(rhs, 15),
                             "abs_dev": mp.nstr(abs(s - rhs), 4)}
    print("B x=%-8s dev = %s" % (mp.nstr(x, 4), B_rows[mp.nstr(x, 6)]["abs_dev"]))
receipt["checks"]["B_partial_fractions"] = B_rows

# ---------- C. Kronecker-Hurwitz (exact) ----------
def H_hurwitz(N):
    if N == 0:
        return QQ(-1) / 12
    if N < 0 or N % 4 in (1, 2):
        return QQ(0)
    return QQ(pari(N).qfbhclassno())

fails = []
C_sample = {}
for n in range(1, 61):
    lhs = QQ(0)
    t = 0
    while t * t <= 4 * n:
        if t == 0:
            lhs += H_hurwitz(4 * n)
        else:
            lhs += 2 * H_hurwitz(4 * n - t * t)
        t += 1
    lam = sum(min(d, n // d) for d in divisors(n))
    rhs = 2 * sigma(n, 1) - lam
    if lhs != rhs:
        fails.append(int(n))
    if n in (1, 2, 6, 12, 30, 60):
        C_sample[str(n)] = {"lhs": str(lhs), "2sigma1_minus_lambda": str(rhs),
                            "sigma1": int(sigma(n, 1)), "lambda": int(lam)}
receipt["checks"]["C_kronecker_hurwitz"] = {
    "n_tested": 60, "n_fail": len(fails), "failures": fails[:10],
    "sample": C_sample}
print("C Kronecker-Hurwitz exact: fails %d/60 ; sample n=12: %s"
      % (len(fails), C_sample["12"]))

# ---------- D. 116 roots vs Gram points and comb ----------
ROOTS = [mpf("14.1347251453"), mpf("21.0220562199"), mpf("25.1902590047"),
         mpf("25.3757564558"), mpf("29.2797189875"), mpf("31.8069596889"),
         mpf("33.1836815191")]
GAMMAS = [mpf("14.134725141"), mpf("21.022039639"), mpf("25.010857580"),
          mpf("30.424876126"), mpf("32.935061588")]
grams = []
for k in range(-1, 8):
    g = findroot(lambda t: siegeltheta(t) - k * mpi, mpf(10) + 3 * (k + 1))
    grams.append(g)
L5 = mp.log(5)
comb_spacing = 2 * mpi / L5
D_rows = []
for r in ROOTS:
    dg = min(abs(r - g) for g in grams)
    dz = min(abs(r - g) for g in GAMMAS)
    D_rows.append({"root": mp.nstr(r, 12),
                   "dist_nearest_gram": mp.nstr(dg, 5),
                   "dist_nearest_gamma": mp.nstr(dz, 5)})
receipt["checks"]["D_roots_vs_gram"] = {
    "gram_points": [mp.nstr(g, 10) for g in grams],
    "comb_spacing_2pi_over_L": mp.nstr(comb_spacing, 8),
    "rows": D_rows}
print("D gram points:", [mp.nstr(g, 8) for g in grams])
for row in D_rows:
    print("D root %-14s d(gram) = %-9s d(gamma) = %s"
          % (row["root"], row["dist_nearest_gram"], row["dist_nearest_gamma"]))

def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool):
        return o
    try:
        if o in ZZ:
            return int(o)
    except Exception:
        pass
    if isinstance(o, float):
        return o
    return o if isinstance(o, (str, int)) else str(o)

path = os.path.join(OUT, "118_annihilator_mock_theta_bench.json")
with open(path, "w") as f:
    json.dump(_san(receipt), f, indent=1)
print("saved:", path)
