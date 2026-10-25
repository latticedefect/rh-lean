"""
166_identity_machine_precision.py
Two of the tree's logDeriv-place identities checked as IDENTITIES, both
sides independent, machine precision, no windows (registration in
proof.md, 2026-07-04, BEFORE this run):
(a) the comb place  -zeta'/zeta(s) = sum Lambda(n) n^{-s}  (Mathlib's
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div), primes side by sieve
    to 10^7 (+ smooth tail N^{1-s}/(s-1)), function side mpmath 30 digits;
(b) the keystone (proved tonight, pure trio)  psi(w) = -gamma +
    sum ((n+1)^{-1} - (w+n)^{-1}), Richardson-accelerated partial sums vs
    mpmath digamma on a half-plane grid.
Run: sage 166_identity_machine_precision.py   Data only. 2026-07-04.
"""
from sage.all import prime_range
import numpy as np
import mpmath as mp
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
mp.mp.dps = 30

checks = {}
data = {}

# ---------- (a) the comb identity ----------
N = 10 ** 8
primes = np.array(prime_range(2, N + 1), dtype=np.int64)
data["n_primes"] = int(len(primes))
logp = np.log(primes.astype(np.float64))
# prime powers p^k <= N: build (value, Lambda) arrays
vals = [primes.astype(np.float64)]
lams = [logp]
k = 2
while True:
    pk = primes[primes.astype(np.float64) ** k <= N] ** k
    if len(pk) == 0:
        break
    vals.append(pk.astype(np.float64))
    lams.append(np.log(primes[:len(pk)].astype(np.float64)))
    k += 1
V = np.concatenate(vals)
LAM = np.concatenate(lams)
data["n_prime_powers"] = int(len(V))

rows_a = {}
ok_a2, ok_a34 = True, True
for s_val in [2.0, 2.5, 3.0, 4.0]:
    partial = float(np.sum(LAM * V ** (-s_val)))
    tail = float(N ** (1.0 - s_val) / (s_val - 1.0))
    prime_side = partial + tail
    zeta_side = float(-mp.zeta(s_val, derivative=1) / mp.zeta(s_val))
    dev = abs(prime_side - zeta_side)
    rows_a["s=%.1f" % s_val] = {"prime_side": prime_side,
                                "zeta_side": zeta_side, "abs_dev": dev,
                                "partial": partial, "tail": tail}
    print("  comb s=%.1f: primes %+.15e  zeta %+.15e  dev %.2e"
          % (s_val, prime_side, zeta_side, dev), flush=True)
    if s_val == 2.0:
        ok_a2 = ok_a2 and dev <= 1e-9
    else:
        ok_a34 = ok_a34 and dev <= 1e-12
data["comb"] = rows_a
checks["P-166c comb s=2 dev <= 1e-10 (the decade-shrunk fluctuation)"] = bool(rows_a["s=2.0"]["abs_dev"] <= 1e-10)
checks["P-166c shrink factor vs 10^7 in [15, 65] (the sqrt-N law)"] = bool(15.0 <= 1.4019452265756627e-11 / rows_a["s=2.0"]["abs_dev"] <= 65.0)
checks["P-166d s >= 2.5 at the float64 floor (<= 1e-14)"] = bool(all(rows_a["s=%.1f" % sv]["abs_dev"] <= 1e-14 for sv in [2.5, 3.0, 4.0]))

# ---------- (b) the keystone identity ----------
rng_re = np.linspace(0.25, 4.0, 5)
rng_im = np.linspace(-10.0, 10.0, 4)
Ns = np.array([200000, 400000, 800000], dtype=np.int64)
rows_b = {}
worst = 0.0
for re0 in rng_re:
    for im0 in rng_im:
        w = complex(re0, im0)
        # partial sums S_N = sum_{n<N} ((n+1)^{-1} - (w+n)^{-1}); tail ~ c/N
        Svals = []
        for Nn in Ns:
            n = np.arange(Nn, dtype=np.float64)
            Svals.append(complex(np.sum(1.0 / (n + 1.0) - 1.0 / (w + n))))
        # Richardson on the 1/N sequence (two levels: eliminate 1/N, 1/N^2)
        S1 = [2.0 * Svals[i + 1] - Svals[i] for i in range(2)]
        S2 = (4.0 * S1[1] - S1[0]) / 3.0
        series = complex(-mp.euler) + S2
        ref = complex(mp.digamma(w))
        dev = abs(series - ref)
        worst = max(worst, dev)
        rows_b["w=%.2f%+.2fi" % (re0, im0)] = {"dev": dev}
data["keystone_worst_dev"] = worst
data["keystone_points"] = len(rows_b)
print("  keystone: %d half-plane points, worst dev %.2e" %
      (len(rows_b), worst), flush=True)
checks["P-166b keystone identity: worst dev <= 1e-10 over the grid"] = \
    bool(worst <= 1e-10)

data["runtime_seconds"] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for kk, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", kk))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data["runtime_seconds"]))
with open(os.path.join(OUTDIR, "166b_identity_decade_push.json"),
          "w") as f:
    json.dump({"checks": checks, "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/166b_identity_decade_push.json")
