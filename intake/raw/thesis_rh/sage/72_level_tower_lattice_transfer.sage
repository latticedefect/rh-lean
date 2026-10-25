"""
72_level_tower_lattice_transfer.sage
The lattice face of the transfer: does the p = 167 Hom-lattice structure
(scripts 68/69/70) hold at every level? Primes 11 <= p <= 400. Date 2026-07-01.

Per prime p, on the H(p)^2 lattices L_ij = I_i * conj(I_j) with normalized
Gram Gs = Gram(Nrd)/(N_i N_j):
  (1) genus: det(Gs) = p^2/16 constant  =>  covol = p/4 = p/sigma_1 (linear in p);
  (2) Fricke W_p = B_p(p): involution, permutation, trace, signature, swaps;
  (3) duality: rep numbers of the scaled dual (p/4) Gs^{-1} vs the one-sided
      twist L_{pi(i),j} / the double twist / identity (match counts over H^2);
  (4) rho localization: rho = (2/min_n)^4 det; argmax min_n pairs and whether
      every one touches a CM class (w > 1); levels without CM classes flagged;
  (5) exact identities: Born measure sum_i B_2(i,j)/w_i = sigma_1(2)/w_j;
      Eichler mass sum 1/w_i = (p-1)/12; sum_ij r_ij(1) = 2 sum w_i;
      Ramanujan on the cuspidal spectrum of S = D^{-1/2} B_2 D^{1/2};
      sum_ij r_ij(2) recorded (167: 98 = 2 b^2).
Parallel over primes (BrandtModule rebuilt in worker); raw per-prime records
saved atomically to _out/72_level_tower/p_XXXXXX.json; resumable.
OUTPUT: data only.
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

from sage.all import *
import numpy as np
import json, tempfile, sys

NCPUS = 6
BATCH_SIZE = 4 * NCPUS
P_MIN, P_MAX = 11, 400
NMAX = 14

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUT_DIR = os.path.join(BASE, "_out", "72_level_tower")
os.makedirs(OUT_DIR, exist_ok=True)


def rec_path(p):
    return os.path.join(OUT_DIR, "p_%06d.json" % int(p))


def save_atomic(p, record):
    fd, tmp = tempfile.mkstemp(dir=OUT_DIR, suffix=".tmp")
    with os.fdopen(fd, "w") as fh:
        json.dump(record, fh, default=int)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, rec_path(p))


def rep_list(Gs, nmax):
    H = 2 * Gs
    den = H.denominator()
    Q = QuadraticForm(ZZ, matrix(ZZ, den * H))
    rep = Q.representation_number_list(nmax * den)
    return [int(rep[n * den]) for n in range(nmax)]


@parallel(ncpus=NCPUS)
def compute_prime(p):
    BM = BrandtModule(p)
    n_cls = BM.dimension()
    if n_cls < 3:
        return None
    ideals = BM.right_ideals()
    w = [Integer(x) for x in BM.monodromy_weights()]
    Nrm = [QQ(I.norm()) for I in ideals]

    Gram = [[None] * n_cls for _ in range(n_cls)]
    rep = [[None] * n_cls for _ in range(n_cls)]
    drep = [[None] * n_cls for _ in range(n_cls)]
    det_set = set()
    dual_integral = True
    for i in range(n_cls):
        for j in range(n_cls):
            L = ideals[i].multiply_by_conjugate(ideals[j])
            b = L.basis()
            G = matrix(QQ, 4, 4,
                       lambda k, l: (b[k] * b[l].conjugate()).reduced_trace() / 2)
            Gs = G / (Nrm[i] * Nrm[j])
            Gram[i][j] = Gs
            det_set.add(Gs.det())
            rep[i][j] = rep_list(Gs, NMAX)
            Dg = (QQ(p) / 4) * Gs.inverse()
            Hd = 2 * Dg
            if Hd.denominator() != 1 or any(Hd[k, k] % 2 != 0 for k in range(4)):
                dual_integral = False
                drep[i][j] = None
            else:
                drep[i][j] = rep_list(Dg, NMAX)

    det_ok = (len(det_set) == 1 and next(iter(det_set)) == QQ(p**2) / 16)

    # Fricke
    W = BM.hecke_matrix(p)
    is_invol = bool(W * W == identity_matrix(n_cls))
    is_perm = all(sorted(W[i, j] for j in range(n_cls)) == [0] * (n_cls - 1) + [1]
                  for i in range(n_cls))
    trW = int(W.trace())
    eig = W.eigenvalues()
    n_plus = int(sum(1 for e in eig if e == 1))
    n_minus = int(sum(1 for e in eig if e == -1))
    pi = [int(next(j for j in range(n_cls) if W[i, j] == 1)) for i in range(n_cls)] if is_perm else None
    swaps = (sorted(set(tuple(sorted((i, pi[i]))) for i in range(n_cls) if pi[i] != i))
             if is_perm else [])

    m_single = m_double = m_id = None
    if is_perm and dual_integral:
        m_single = sum(1 for i in range(n_cls) for j in range(n_cls)
                       if drep[i][j] == rep[pi[i]][j])
        m_double = sum(1 for i in range(n_cls) for j in range(n_cls)
                       if drep[i][j] == rep[pi[i]][pi[j]])
        m_id = sum(1 for i in range(n_cls) for j in range(n_cls)
                   if drep[i][j] == rep[i][j])

    # rho localization: argmax first-contact
    min_n = [[next((n for n in range(1, NMAX) if rep[i][j][n] > 0), None)
              for j in range(n_cls)] for i in range(n_cls)]
    found_all = all(min_n[i][j] is not None for i in range(n_cls) for j in range(n_cls))
    mmax = max(min_n[i][j] for i in range(n_cls) for j in range(n_cls)) if found_all else None
    argmax_pairs = ([[int(i), int(j)] for i in range(n_cls) for j in range(n_cls)
                     if min_n[i][j] == mmax] if found_all else [])
    cm = [i for i in range(n_cls) if w[i] > 1]
    argmax_touches_cm = (bool(all(a in cm or b in cm for a, b in argmax_pairs))
                         if (found_all and cm) else None)

    # exact identities
    T2 = BM.hecke_matrix(2)
    born_ok = all(sum(T2[i, j] / w[i] for i in range(n_cls)) == sigma(2, 1) / w[j]
                  for j in range(n_cls))
    mass_ok = (sum(QQ(1) / x for x in w) == QQ(p - 1) / 12)
    sum_r1 = sum(rep[i][j][1] for i in range(n_cls) for j in range(n_cls))
    sum_r1_ok = (sum_r1 == 2 * sum(w))
    sum_r2 = sum(rep[i][j][2] for i in range(n_cls) for j in range(n_cls))

    B_np = np.array([[float(T2[i, j]) for j in range(n_cls)] for i in range(n_cls)])
    w_np = np.array([float(x) for x in w])
    S = np.diag(1.0 / np.sqrt(w_np)) @ B_np @ np.diag(np.sqrt(w_np))
    sym_err = float(np.max(np.abs(S - S.T)))
    evs = np.linalg.eigvalsh(S)
    idx = int(np.argmin(np.abs(evs - 3.0)))
    cusp = [float(v) for k, v in enumerate(evs) if k != idx]
    ram_ok = bool(max(abs(v) for v in cusp) <= 2.0 * np.sqrt(2.0) + 1e-9) if cusp else True

    return {
        "p": int(p), "H": int(n_cls),
        "weights": [int(x) for x in w],
        "cm_classes": [int(x) for x in cm],
        "h_minus_p": int(QuadraticField(-p, 'a').class_number()),
        "det_ok_p2_16": bool(det_ok),
        "dual_integral": bool(dual_integral),
        "W_involution": bool(is_invol), "W_permutation": bool(is_perm),
        "W_trace": trW, "W_signature": [n_plus, n_minus],
        "W_swapped_pairs": [[int(a), int(b)] for a, b in swaps],
        "dual_match_single": (int(m_single) if m_single is not None else None),
        "dual_match_double": (int(m_double) if m_double is not None else None),
        "dual_match_identity": (int(m_id) if m_id is not None else None),
        "pairs_total": int(n_cls * n_cls),
        "first_contact_found": bool(found_all),
        "min_n_max": (int(mmax) if mmax is not None else None),
        "argmax_min_n_pairs": argmax_pairs,
        "argmax_touches_cm": argmax_touches_cm,
        "min_n_matrix": ([[int(min_n[i][j]) for j in range(n_cls)] for i in range(n_cls)]
                         if found_all else None),
        "born_measure_ok": bool(born_ok),
        "mass_ok": bool(mass_ok),
        "sum_r1": int(sum_r1), "sum_r1_ok": bool(sum_r1_ok),
        "sum_r2": int(sum_r2),
        "sum_2w": int(2 * sum(w)),
        "eigs_full": [float(v) for v in evs],
        "sym_err": sym_err,
        "ramanujan_ok": bool(ram_ok),
    }


print("=" * 78)
print(" LEVEL TOWER LATTICE TRANSFER -- primes %d..%d, %d cores" % (P_MIN, P_MAX, NCPUS))
print("=" * 78)

all_primes = [int(x) for x in primes(P_MIN, P_MAX)]
todo = [x for x in all_primes if not os.path.exists(rec_path(x))]
print("  %d primes, %d already done, %d queued" % (
    len(all_primes), len(all_primes) - len(todo), len(todo)))
sys.stdout.flush()

todo.sort()
nbatch = (len(todo) + BATCH_SIZE - 1) // BATCH_SIZE
for bi in range(nbatch):
    batch = todo[bi * BATCH_SIZE:(bi + 1) * BATCH_SIZE]
    for arg, record in compute_prime(batch):
        if not isinstance(record, dict):
            continue
        save_atomic(record["p"], record)
    print("  batch %d/%d (p<=%d) saved" % (bi + 1, nbatch, batch[-1]))
    sys.stdout.flush()

# ---------------- aggregate from receipts ----------------
recs = []
for x in all_primes:
    if os.path.exists(rec_path(x)):
        with open(rec_path(x)) as fh:
            r = json.load(fh)
        if r.get("p"):
            recs.append(r)

n = len(recs)
agg = {
    "primes": n,
    "det_p2_16": sum(1 for r in recs if r["det_ok_p2_16"]),
    "dual_integral": sum(1 for r in recs if r["dual_integral"]),
    "W_involution": sum(1 for r in recs if r["W_involution"]),
    "W_permutation": sum(1 for r in recs if r["W_permutation"]),
    "dual_single_full": sum(1 for r in recs
                            if r["dual_match_single"] == r["pairs_total"]),
    "dual_double_full": sum(1 for r in recs
                            if r["dual_match_double"] == r["pairs_total"]),
    "born_measure": sum(1 for r in recs if r["born_measure_ok"]),
    "mass": sum(1 for r in recs if r["mass_ok"]),
    "sum_r1_eq_2sumw": sum(1 for r in recs if r["sum_r1_ok"]),
    "ramanujan": sum(1 for r in recs if r["ramanujan_ok"]),
    "levels_with_cm": sum(1 for r in recs if r["cm_classes"]),
    "argmax_touches_cm_true": sum(1 for r in recs if r["argmax_touches_cm"] is True),
    "argmax_touches_cm_false": sum(1 for r in recs if r["argmax_touches_cm"] is False),
    "W_trace_eq_h_minus_p": sum(1 for r in recs if r["W_trace"] == r["h_minus_p"]),
    "range": [P_MIN, P_MAX],
}
save_atomic(0, agg)

print("-" * 78)
print("  RESULTS over %d primes:" % n)
for k in ["det_p2_16", "dual_integral", "W_involution", "W_permutation",
          "dual_single_full", "dual_double_full", "born_measure", "mass",
          "sum_r1_eq_2sumw", "ramanujan"]:
    print("    %-22s %d/%d" % (k, agg[k], n))
print("    levels with CM classes:      %d/%d" % (agg["levels_with_cm"], n))
print("    argmax touches CM (T/F):     %d / %d" % (
    agg["argmax_touches_cm_true"], agg["argmax_touches_cm_false"]))
print("    trace(W_p) = h(-p):          %d/%d" % (agg["W_trace_eq_h_minus_p"], n))
print("    (W_trace, h_minus_p) first 12:",
      [(r["p"], r["W_trace"], r["h_minus_p"]) for r in recs[:12]])
print("    sum_r2 first 12:", [(r["p"], r["sum_r2"]) for r in recs[:12]])
print("saved -> _out/72_level_tower/p_000000.json")
