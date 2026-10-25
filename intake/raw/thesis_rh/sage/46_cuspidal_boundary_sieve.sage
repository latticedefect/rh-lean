"""
125_sieve_cuspidal_massive.sage
Cuspidal sieve. Primes to 10000. Date: 2026-07-01.
Successor to 124. Corrections:
  (1) explicit mass-weighted symmetrization. Brandt B2 obeys the Eichler
      relation B D = D B^T with D = diag(monodromy_weights), w_i = |O_i^*|/2
      in {1,2,3}. Hence S = D^{-1/2} B D^{1/2} is genuinely symmetric with
      the same spectrum, and eigvalsh(S) is exact (matches eigvals(B).real
      to 1e-15). The bug in 124 was eigvalsh(B) on the raw non-symmetric
      matrix (diverged up to 1.04 at p=23 / 0.83 at p=167).
  (2) drop the Eisenstein mode lambda = q+1 = 3 = sigma_1(2), the all-ones
      right eigenvector (B*1 = 3*1 exactly; the vacuum / massless mode). Its
      factor (1-u)(1-2u) has roots off the critical circle. Ramanujan
      |lambda| <= 2*sqrt(q) governs the cuspidal space only.
Parallel: Sage @parallel(ncpus=NCPUS) over primes. BrandtModule cannot be
pickled, so workers take the integer p and rebuild BrandtModule(p) inside;
they return picklable dict records. BLAS threads pinned to 1 so the process
pool owns the parallelism.
Raw per-prime records saved atomically (tmp + os.replace) to
_out/125_sieve_cuspidal/p_XXXXXX.json as workers complete; run is resumable
(existing primes skipped) and never truncates prior output.
OUTPUT: data only.
"""

import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

from sage.all import *
import numpy as np
import json, tempfile, sys

NCPUS = 6            # 5 performance + 1 efficiency core; leaves headroom for the system
BATCH_SIZE = 4 * NCPUS   # primes dispatched per wave; ascending, checkpoint per batch
PMAX = 20000         # upper prime bound (extends the p<10000 dataset)
phi = float((1 + sqrt(5)) / 2)
q = 2
r_c = 1.0 / np.sqrt(q)
r_fold = r_c / phi
r_out = phi * r_c
THETA_PTS = 500
thetas = np.linspace(0, 2*np.pi, THETA_PTS)

u_circle = r_c * np.exp(-1j * thetas)
u_inside = r_fold * np.exp(-1j * thetas)
u_outside = r_out * np.exp(-1j * thetas)

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUT_DIR = os.path.join(BASE, "_out", "46_cuspidal_boundary_sieve")
os.makedirs(OUT_DIR, exist_ok=True)


def rec_path(p):
    return os.path.join(OUT_DIR, "p_%06d.json" % int(p))


def save_atomic(p, record):
    fd, tmp = tempfile.mkstemp(dir=OUT_DIR, suffix=".tmp")
    with os.fdopen(fd, "w") as fh:
        json.dump(record, fh, default=int)   # Sage Integer -> int, robust
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, rec_path(p))


def test_three_radii(evs):
    lam = np.array(evs)[:, np.newaxis]
    out = {}
    for label, u in [('circle', u_circle), ('inside', u_inside), ('outside', u_outside)]:
        u_row = u[np.newaxis, :]
        P = 1.0 - lam * u_row + q * u_row * u_row
        out[label] = float(np.exp(np.min(np.sum(np.log(np.abs(P)), axis=0))))
    return out


@parallel(ncpus=NCPUS)
def compute_prime(p):
    BM = BrandtModule(p)
    nn = BM.dimension()
    if nn < 3:
        return None
    B_np = np.array(matrix(ZZ, nn, nn, lambda i, j: BM.hecke_matrix(2)[i, j]), dtype=float)
    w = np.array([float(x) for x in BM.monodromy_weights()], dtype=float)
    S = np.diag(1.0/np.sqrt(w)) @ B_np @ np.diag(np.sqrt(w))
    sym_err = float(np.max(np.abs(S - S.T)))
    evs = np.linalg.eigvalsh(S)

    idx = int(np.argmin(np.abs(evs - (q + 1))))
    eisenstein = float(evs[idx])
    evs_cusp = [float(v) for i, v in enumerate(evs) if i != idx]

    det_min = test_three_radii(evs_cusp)
    max_abs_cusp = float(np.max(np.abs(evs_cusp))) if evs_cusp else 0.0

    return {
        "p": int(p),
        "H": int(nn),
        "q": int(q),
        "weights": [int(x) for x in w],
        "eigs_full": evs.tolist(),
        "eisenstein": eisenstein,
        "eigs_cuspidal": evs_cusp,
        "max_abs_cuspidal": max_abs_cusp,
        "sym_err": sym_err,
        "ramanujan_bound": float(2.0 * np.sqrt(q)),
        "ramanujan_ok": bool(max_abs_cusp <= 2.0 * np.sqrt(q) + 1e-9),
        "radii": {"r_fold": float(r_fold), "r_c": float(r_c), "r_out": float(r_out)},
        "det_min": det_min,
        "boundary_pass": bool(det_min['circle'] < det_min['inside'] and det_min['circle'] < det_min['outside']),
        "inside_pass": bool(det_min['inside'] > 0),
        "outside_pass": bool(det_min['outside'] > 0),
    }


print("=" * 72)
print(" CUSPIDAL SIEVE — %d cores, batches of %d (ascending), S=D^-1/2 B D^1/2, P<%d" % (NCPUS, BATCH_SIZE, PMAX))
print("=" * 72)

all_primes = [int(p) for p in primes(11, PMAX)]

boundary_pass = inside_pass = outside_pass = ramanujan_ok = total = 0
todo = []
for p in all_primes:
    if os.path.exists(rec_path(p)):
        try:
            with open(rec_path(p)) as fh:
                r = json.load(fh)
            total += 1
            boundary_pass += int(r["boundary_pass"])
            inside_pass += int(r["inside_pass"])
            outside_pass += int(r["outside_pass"])
            ramanujan_ok += int(r["ramanujan_ok"])
        except Exception:
            todo.append(p)
    else:
        todo.append(p)

print("  %d primes total, %d already done, %d queued on %d cpus" % (
    len(all_primes), total, len(todo), NCPUS))
print("  radii: r_fold=%.6f  r_c=%.6f  r_out=%.6f" % (r_fold, r_c, r_out))
sys.stdout.flush()

todo.sort()   # ascending: batches advance in prime order
nbatch = (len(todo) + BATCH_SIZE - 1) // BATCH_SIZE
done_this_run = 0
for bi in range(nbatch):
    batch = todo[bi*BATCH_SIZE:(bi+1)*BATCH_SIZE]
    # one wave of at most NCPUS workers at a time; batch completes before the next
    for arg, record in compute_prime(batch):
        if not isinstance(record, dict):
            continue
        save_atomic(record["p"], record)
        total += 1
        done_this_run += 1
        boundary_pass += int(record["boundary_pass"])
        inside_pass += int(record["inside_pass"])
        outside_pass += int(record["outside_pass"])
        ramanujan_ok += int(record["ramanujan_ok"])
    print("  batch %d/%d (p<=%d) total=%d bnd=%d in=%d out=%d ram=%d" % (
        bi + 1, nbatch, batch[-1], total, boundary_pass,
        inside_pass, outside_pass, ramanujan_ok))
    sys.stdout.flush()

summary = {
    "primes_tested": total,
    "boundary_pass": boundary_pass,
    "inside_pass": inside_pass,
    "outside_pass": outside_pass,
    "ramanujan_ok": ramanujan_ok,
    "range": [int(11), int(PMAX)],
    "q": int(q),
    "ncpus": int(NCPUS),
}
save_atomic(0, summary)

print("\n  RESULTS:")
print("  Primes tested:     %d" % total)
print("  Boundary-only:     %d/%d" % (boundary_pass, total))
print("  Inside positive:   %d/%d" % (inside_pass, total))
print("  Outside positive:  %d/%d" % (outside_pass, total))
print("  Ramanujan cuspidal:%d/%d" % (ramanujan_ok, total))
