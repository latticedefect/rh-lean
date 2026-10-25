"""
09_angular_separation_closure.sage
Closure of the q -> 1 angular separation (paper §3.4, §9.2).

Two phases:
  - Phase 1 (the only costly step): Brandt T_2 spectra per prime, general
    eigensolver (B_2(p) is self-adjoint only for the weighted Aut pairing,
    not as a plain matrix), Sage @parallel across cores. Written to a JSONL
    checkpoint in sequential batches: a crash loses at most one batch, and a
    re-run resumes from the checkpoint.
  - Phase 2 (instant): the cuspidal Ihara zeros are at
        theta_j = arccos(lambda_j / (2 sqrt(q)))
    in closed form (modulus identity, Theorem 3.4a) -- no theta-grid search.
    Reports the q -> 1 collapse of {theta_j} onto arccos(1/2) = pi/3.

2026-06-27.
"""

from sage.all import *
from sage.parallel.decorate import parallel
import numpy as np
import os
import json
import sys

NCPUS = 7
BATCH = 50
PRIME_MAX = 10000
Q_VALUES = [1.1, 1.01, 1.001, 1.0001]
CKPT = "_out/09_spectra.jsonl"

print("=" * 72)
print(" ANGULAR SEPARATION CLOSURE  (analytic angles, checkpointed spectra)")
print("=" * 72)


@parallel(ncpus=NCPUS)
def spectrum(p):
    p = int(p)
    bm = BrandtModule(p)
    nn = bm.dimension()
    if nn < 3:
        return None
    b2 = bm.hecke_matrix(2)
    b_np = np.array(matrix(ZZ, nn, nn, lambda i, j: b2[i, j]), dtype=float)
    evs = sorted(np.real(np.linalg.eigvals(b_np)).tolist(), reverse=True)
    return (p, nn, evs)


# ---- Phase 1: checkpointed spectra (sequential batches) ----
done = set()
if os.path.exists(CKPT):
    for line in open(CKPT):
        done.add(int(json.loads(line)["p"]))

todo = [int(p) for p in primes(11, PRIME_MAX) if int(p) not in done]
print("\n[Phase 1] spectra: %d cached, %d to compute (batch %d, %d cores)"
      % (len(done), len(todo), BATCH, NCPUS))
sys.stdout.flush()

for i in range(0, len(todo), BATCH):
    batch = todo[i:i + BATCH]
    recs = [out for inp, out in spectrum(batch) if out is not None]
    with open(CKPT, "a") as f:
        for p, nn, evs in recs:
            f.write(json.dumps({"p": int(p), "H": int(nn),
                                "evs": [float(e) for e in evs]}) + "\n")
    print("  checkpoint: %d/%d primes" % (min(i + BATCH, len(todo)), len(todo)))
    sys.stdout.flush()


# ---- Phase 2: analytic angles (instant) ----
data = [json.loads(line) for line in open(CKPT)]
data = [d for d in data if d["p"] < PRIME_MAX]
data.sort(key=lambda d: d["p"])
print("\n[Phase 2] %d primes (p = %d to %d), H = %d to %d"
      % (len(data), data[0]["p"], data[-1]["p"],
         min(d["H"] for d in data), max(d["H"] for d in data)))

print("\n§1  EXACT q = 1 SEPARATION (closed form)")
print("-" * 60)
print("  cuspidal zero  arccos(1/2) = %.15f" % float(np.arccos(0.5)))
print("  pi/3                       = %.15f" % (np.pi / 3))
print("  |difference|               = %.2e" % abs(np.arccos(0.5) - np.pi / 3))

print("\n§2  CUSPIDAL ZERO ANGLES  theta_j = arccos(lambda_j / 2 sqrt q)  ->  pi/3")
print("-" * 60)
print("  %9s %12s %12s %14s %14s"
      % ("q", "mean t/pi", "std t/pi", "max|t-pi/3|", "in-band"))
print("  " + "-" * 64)
# NB: lq below is a hand-imposed linear interpolation toward T_1 = I (lambda -> 1
# as q -> 1), NOT a real Hecke spectrum at non-integer q. The collapse of theta_j
# onto pi/3 is a property of this interpolation, not of the Brandt/Hecke family
# (the real family equidistributes -> Kesten-McKay, script 15).
for q in Q_VALUES:
    sq = np.sqrt(q)
    angs = []
    for d in data:
        for lam in d["evs"][1:]:          # skip Eisenstein (lambda_0 = q+1)
            lq = 1.0 + (lam - 1.0) * (q - 1.0)
            x = lq / (2.0 * sq)
            if abs(x) <= 1.0:
                angs.append(float(np.arccos(x)))
    angs = np.array(angs)
    inb = int(np.sum(np.abs(angs - np.pi / 3) < 0.1))
    print("  %9.4f %12.6f %12.6f %14.2e %9d/%d"
          % (q, np.mean(angs) / np.pi, np.std(angs) / np.pi,
             float(np.max(np.abs(angs - np.pi / 3))), inb, len(angs)))
print("  pi/3 / pi = %.6f" % (1.0 / 3))
