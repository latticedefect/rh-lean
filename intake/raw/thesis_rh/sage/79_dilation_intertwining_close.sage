"""
79_dilation_intertwining_close.sage
The invariance receipt (the last check of the day): the crystal's sector is
carried by the discrete scale action, exactly.

A  sigma-localization as measured convergence: the photon's Euler product
   prod_{q <= Q} (1 - (q+1)q^{-s} + q^{1-2s})^{-1} -> zeta(s) zeta(s-1),
   at test points Re(s) > 2; relative error vs Q (the finite -> infinite
   identification, measured with rate).
B  the E-map intertwines dilations exactly: E(f)(u) = u^{1/2} sum_{n>=1} f(nu)
   satisfies E(f(q.))(u) = q^{-1/2} E(f)(qu) for the prime scalings q
   (machine-precision check on Riemann's h).
C  the reflection on the same object: k = E(h) has k(u) = k(1/u) (theta
   functional equation; re-check to machine at fresh points).
OUTPUT: data only. Date 2026-07-01.
"""
from sage.all import prime_range
import numpy as np
import mpmath as mp
import json, os

mp.mp.dps = 25

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}

# ---------------- A : sigma-localization, measured ----------------
spts = [mp.mpf('2.5'), mp.mpf('3.0'), mp.mpc('2.5', '5.0')]
rows = []
for s in spts:
    target = mp.zeta(s) * mp.zeta(s - 1)
    errs = []
    for Q in [10, 100, 1000, 10000]:
        prod = mp.mpf(1)
        for q in prime_range(2, Q + 1):
            q = mp.mpf(int(q))
            loc = 1 - (q + 1) * q**(-s) + q * q**(-2 * s)
            prod /= loc
        errs.append(float(abs(prod - target) / abs(target)))
    rows.append({'s': str(s), 'rel_err_Q_10_100_1000_10000': errs})
data['sigma_localization'] = rows
checks['A1 photon Euler product -> zeta(s)zeta(s-1): rel err decreasing in Q, all s'] = bool(
    all(all(r['rel_err_Q_10_100_1000_10000'][i + 1] < r['rel_err_Q_10_100_1000_10000'][i]
            for i in range(3)) for r in rows))
checks['A2 rel err < 1e-2 at Q = 10000, all s (edge s = 2.5 converges at the prime-tail rate)'] = bool(
    all(r['rel_err_Q_10_100_1000_10000'][-1] < 1e-2 for r in rows))


# ---------------- B : E-map intertwines the prime dilations ----------------
def h_fn(u):
    return (mp.pi / 2) * u * u * (2 * mp.pi * u * u - 3) * mp.e**(-mp.pi * u * u)


def E_map(f, u, nmax=200):
    return mp.sqrt(u) * mp.fsum(f(n * u) for n in range(1, nmax))


int_err = 0.0
for q in [2, 3, 5, 7]:
    for u0 in [mp.mpf('0.4'), mp.mpf('0.9'), mp.mpf('1.7')]:
        lhs = E_map(lambda x: h_fn(int(q) * x), u0)
        rhs = E_map(h_fn, int(q) * u0) / mp.sqrt(int(q))
        int_err = max(int_err, float(abs(lhs - rhs) / max(abs(rhs), mp.mpf('1e-30'))))
data['intertwining_max_rel_err'] = float(int_err)
checks['B  E(f(q.))(u) = q^{-1/2} E(f)(qu) exact for q in {2,3,5,7} (< 1e-18)'] = bool(
    int_err < 1e-18)

# ---------------- C : the reflection on k = E(h) ----------------
refl_err = 0.0
for u0 in [mp.mpf('0.3'), mp.mpf('0.55'), mp.mpf('0.8')]:
    k1 = E_map(h_fn, u0, nmax=400)
    k2 = E_map(h_fn, 1 / u0, nmax=400)
    refl_err = max(refl_err, float(abs(k1 - k2) / abs(k1)))
data['reflection_max_rel_err'] = float(refl_err)
checks['C  k(u) = k(1/u) (theta functional equation, < 1e-13)'] = bool(refl_err < 1e-13)

print("=" * 78)
print(" 79_dilation_intertwining_close  --  the invariance receipt")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
for r in rows:
    print("  s = %-12s  rel err (Q=10,100,1000,10000): %s" % (
        r['s'], ["%.2e" % e for e in r['rel_err_Q_10_100_1000_10000']]))
print("  intertwining max rel err:", data['intertwining_max_rel_err'])
print("  reflection   max rel err:", data['reflection_max_rel_err'])
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "79_dilation_intertwining_close.json"), "w") as fjs:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, fjs, indent=2, default=float)
print("saved -> _out/79_dilation_intertwining_close.json")
