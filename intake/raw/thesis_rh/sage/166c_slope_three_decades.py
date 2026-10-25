"""
166c_slope_three_decades.py
The zero-fluctuation SLOPE test at three decades (registration in
proof.md, 2026-07-04, BEFORE this run): s = 1.5 residuals of
-zeta'/zeta(s) - [sieve sum + smooth tail] at N in {1e7, 1e8, 1e9},
segmented sieve (5e7 blocks; primes never held whole). RH's N^{1/2-s}
law = log-log slope -1.0; off-line beta gives beta - 1.5.
Also: s = 2 at 1e9 (floor-limited, registered as such).
Run: sage 166c_slope_three_decades.py   Data only. 2026-07-04.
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
mp.mp.dps = 40

checks = {}
data = {}

NS = [10 ** 7, 10 ** 8, 10 ** 9]
SVALS = [1.5, 2.0]
BLOCK = 5 * 10 ** 7

# running partial sums per s, recorded at each checkpoint N
partial = {s: 0.0 for s in SVALS}
records = {s: {} for s in SVALS}
lo = 2
for hi in range(BLOCK, NS[-1] + 1, BLOCK):
    t1 = time.time()
    pr = np.array(prime_range(lo, hi + 1), dtype=np.float64)
    if len(pr):
        lp = np.log(pr)
        for s in SVALS:
            partial[s] += float(np.sum(lp * pr ** (-s)))
    # prime powers p^k in (lo, hi]: p <= sqrt(hi), k >= 2
    proots = np.array(prime_range(2, int(hi ** 0.5) + 2), dtype=np.float64)
    for p0 in proots:
        pk = p0 * p0
        while pk <= hi:
            if pk > lo - 1 and pk >= lo:
                for s in SVALS:
                    partial[s] += float(np.log(p0) * pk ** (-s))
            pk *= p0
    for Ncp in NS:
        if lo <= Ncp <= hi:
            for s in SVALS:
                records[s][Ncp] = partial[s]
    print("  block (%d, %d] done (%.0fs)" % (lo - 1, hi, time.time() - t1),
          flush=True)
    lo = hi + 1

# NOTE: checkpoints inside blocks — the sieve is blockwise, so only
# block-aligned checkpoints are exact; NS are all block-aligned except 1e7.
# Handle 1e7 exactly: recompute the small case directly.
pr7 = np.array(prime_range(2, 10 ** 7 + 1), dtype=np.float64)
lp7 = np.log(pr7)
for s in SVALS:
    tot = float(np.sum(lp7 * pr7 ** (-s)))
    proots = pr7[pr7 <= 10 ** 3.5]
    for p0 in proots:
        pk = p0 * p0
        while pk <= 10 ** 7:
            tot += float(np.log(p0) * pk ** (-s))
            pk *= p0
    records[s][10 ** 7] = tot

residuals = {}
for s in SVALS:
    zeta_side = float(-mp.zeta(s, derivative=1) / mp.zeta(s))
    rows = {}
    for Ncp in NS:
        prime_side = records[s][Ncp] + float(Ncp ** (1.0 - s) / (s - 1.0))
        rows[str(Ncp)] = {"prime_side": prime_side,
                          "residual": abs(prime_side - zeta_side)}
        print("  s=%.1f N=1e%d: residual %.3e"
              % (s, int(np.log10(Ncp)), rows[str(Ncp)]["residual"]),
              flush=True)
    residuals[s] = rows
data["residuals"] = {str(s): residuals[s] for s in SVALS}

# the slope at s = 1.5 over the three decades
r15 = [residuals[1.5][str(N)]["residual"] for N in NS]
slope = float(np.polyfit(np.log10(NS), np.log10(r15), 1)[0])
data["slope_s15"] = slope
print("  s=1.5 slope over three decades: %.4f (RH law: -1.0)" % slope,
      flush=True)
checks["P-166f s=1.5 log-log slope in [-1.35, -0.75]"] = \
    bool(-1.35 <= slope <= -0.75)
checks["P-166g s=2 at 1e9 in the floor region (<= 2e-14)"] = \
    bool(residuals[2.0][str(10 ** 9)]["residual"] <= 2e-14)
data["runtime_seconds"] = float(time.time() - T0)
checks["P-166h runtime < 8 min"] = bool(data["runtime_seconds"] < 480)

print("=" * 78)
nfail = 0
for kk, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", kk))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data["runtime_seconds"]))
with open(os.path.join(OUTDIR, "166c_slope_three_decades.json"), "w") as f:
    json.dump({"checks": checks, "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/166c_slope_three_decades.json")
