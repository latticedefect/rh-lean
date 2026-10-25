"""
278b_phi4_combinations_extended_tower.sage (2026-09-02, W2b) -- test COMBINATIONS of
W2's candidates B (Q_J + kappa_B*Q_E, kappa_B=3/4) and C (golden-pair CPT re-sign) on an
EXTENDED tower, basis-free, NO prime excluded, falsifier registered before running.

Erratum to 2026-09-02mm (Tom: "why are you rejecting it -- it might just need something
else too"): B buys positivity (8/9 clean) at the cost of a growing p-trend (corr 0.79/0.84);
C kills the p-trend at L=4 (corr 0.04) at the cost of positivity (5/9) -- complementary
defects, never combined until now.

Amendment (Tom: "9 primes -- how do you know it doesn't revert"): the four primes W2
excluded (191, 251, 1061, 1319) were excluded because a PER-MODE decomposition
z_i = (U^T Zs U)_ii broke on near-degenerate S2 eigenvalues (eigh returns an arbitrary
orthonormal basis within a degenerate eigenspace, so individual z_i, hence individual
z_i^2, are basis-DEPENDENT there). The FIX (this script): the golden re-sign correction
never needs individual z_i. J = sum_lambda sgn(lambda) Pi_lambda (projector per EIGENSPACE,
basis-free regardless of internal degeneracy), so re-signing the golden-negative
eigenspace(s) changes Tr(J Z^2) by exactly 2*Tr(Pi_gn Z^2) -- a projector trace, basis-free
by construction. We compute this as G_raw = ||Ublock^T @ Zs @ Ublock||_F^2 (Ublock = the
matching eigenvector columns; Frobenius norm is invariant under orthogonal rotation of
Ublock's columns, i.e. under any choice of orthonormal basis for the SAME eigenspace) --
provably equal to Tr(Pi_gn Zs Pi_gn Zs), and reduces to the old per-mode z_i^2 exactly in
the non-degenerate case (since [S2,Z]=0, a simple S2-eigenvalue's eigenvector is forced to
be an eigenvector of Z too: Zu = mu*u, so ||Zu||^2 = mu^2 = (u^T Z u)^2). No prime excluded.

Forms tested (REGISTERED, ledger 2026-09-02mm amendment, before this run):
  Q_J, Q_E: identical machinery to 231/252/254/278 (Q_J = 12(Tr(J Z^2)-e^2)/(p-1) etc).
  G(p,L)  := 12*G_raw/(p-1), G_raw = sum_{golden eigenspaces with sgn(lambda)<0} of the
             projector-trace above (so literal Candidate C = Q_J + 2*G exactly).
  F1 "BC"        = Q_J + (3/4)*Q_E + 2*G                       (beta,gamma)=(3/4, 2)
  F2 "BC_b512"   = Q_J + (3/4)*(5/12)*Q_E + 2*G                 (5/12) on beta -- 233's Q5 rescale
  F3 "BC_g56"    = Q_J + (3/4)*Q_E + 2*(5/12)*G                 (5/12) on gamma
  F4 "BC_fit"    = Q_J + BETA_FIT*Q_E + 2*G, BETA_FIT solved from F4(p=499,L=4)=W(L=4)
                   exactly, held fixed at every other cell (gamma=2 held fixed, only the
                   Q_E share is the free dial, per the registration).

Tower (REGISTERED, amendment (b)): golden primes = the FULL existing census (129+130+131
receipts, x^2+x-1 | charpoly(B(2)), no re-detection needed -- 28 primes, 23..3583) UNION
the 5 mandate generic primes (101,211,499,1009,2003, from 231) UNION the 233 list's
remaining 13 generic primes (131,173,223,283,373,487,631,821,1069,1381,1801,2341,3001),
= 45 distinct primes, processed in ASCENDING p (mixing golden/generic, not golden-then-
generic) so a time-budget cutoff still yields a representative range of BOTH types rather
than exhausting one before touching the other. is_golden per CELL is detected LIVE from
the data (nonzero golden eigenvalue count), not from list membership (p=499 sits in both
lists -- it is golden AND was 231's generic anchor; kept as-is, tagged from data).

Timing (measured this session, single sage process, BrandtModule(p) + hecke_matrix(m) for
m in {2,3,5,7,11,13,17,19}, the L=6 support set -- L=4,5 support sets are subsets, so Sage's
per-instance Hecke-matrix cache, confirmed at p=1319 m=7 second-call 0.000s, makes L=4,5
essentially free once L=6's matrices exist for a prime): p=499 4.27s, p=677 5.37s,
p=1009 8.28s, p=1319 13.91s, p=1459 12.21s, p=1811 15.14s, p=2003 17.09s, p=2293 22.20s,
p=2861 24.45s -- roughly linear in dim(p) ~ p/12, cost(p) ~ p/110 seconds. Summed over all
45 candidate primes this model gives ~544s; a live wall-clock budget check (soft cutoff
480s before STARTING a new prime, hard `timeout` wrapper at the shell level) is used
instead of trusting the extrapolation -- ETA ~8-9 min stated, exact reach reported in the
receipt's "truncated" field. Single process, no @parallel (275 holds five cores).
Receipts incremental: sage/_out/278b_phi4_combinations_extended_tower.jsonl (one line per
cell, appended immediately) and the consolidated .json (rewritten after every cell).
"""
import json, os, time
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30
os.makedirs("sage/_out", exist_ok=True)

T0 = time.time()
BUDGET_SEC = 480.0   # soft: stop STARTING new primes past this elapsed time

PHI = (1.0 + msqrt(5.0)) / 2.0
INV_PHI = 1.0 / PHI
TOL = 0.01

# field content (BTV, Ch4 script 45 sec 5 / Ch16 253) -- provenance for beta=3/4, gamma=2
n_A, n_F, n_s1, n_s0 = 12, 48, 0, 36
BETA_B = float(n_s0) / float(n_F)          # 3/4, Candidate B's original coefficient
GAMMA_C = 2.0                              # Candidate C's original coefficient
FIVE_TWELFTHS = 5.0 / 12.0                 # 233's Q5 = (5/12)*Q_J rescale, "the 12/5 mirror-counting normalization"

# ---- tower ----
GOLDEN_CENSUS = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499, 677, 1061,       # 129 (pmax 1200)
                 1319, 1459, 1657, 1811, 1831, 2039, 2293,                       # 130 (1201-2600)
                 2617, 2633, 2777, 2861, 3049, 3089, 3229, 3463, 3583]           # 131 (2601-3600)
GENERIC_MANDATORY = [101, 211, 499, 1009, 2003]                                 # 231
GENERIC_233_EXTRA = [131, 173, 223, 283, 373, 487, 631, 821, 1069, 1381, 1801, 2341, 3001]  # 233 minus mandatory
ALL_PRIMES = sorted(set(GOLDEN_CENSUS) | set(GENERIC_MANDATORY) | set(GENERIC_233_EXTRA))
GOLDEN_SET = set(GOLDEN_CENSUS)

# ---- machinery identical to 231/252/254/278 ----

def Acorr(t, L):
    if t < 0: t = -t
    if t >= L: return 0.0
    return sinh((L - t) / 2.0) + ((L - t) / 2.0) * cosh(t / 2.0)

def ghat(tau, L):
    from mpmath import sin as msin, cos as mcos
    a = 0.5
    num = a * sinh(a * L / 2.0) * float(mcos(tau * L / 2.0)) + tau * cosh(a * L / 2.0) * float(msin(tau * L / 2.0))
    return 2.0 * num / (a * a + tau * tau)

def balance_weights(B2):
    n = B2.nrows(); w = [None] * n; w[0] = 1.0; queue = [0]
    while queue:
        i = queue.pop()
        for j in range(n):
            if w[j] is None and B2[i, j] != 0 and B2[j, i] != 0:
                w[j] = w[i] * float(B2[i, j]) / float(B2[j, i]); queue.append(j)
    assert all(v is not None for v in w), "disconnected"
    return np.array(w, dtype=float)

# ---- window analytics (p-independent), L = 4, 5, 6 ----
win = {}
for L in [4.0, 5.0, 6.0]:
    X = exp(L); M0 = L / 2.0 + sinh(L / 2.0)
    def integrand(tau):
        tt = float(tau)
        k = float(digamma(mpc(0.25, tt / 2.0)).real) - mlog(mpi)
        return ghat(tt, L) ** 2 * k
    arch = float(mpquad(integrand, [0, 2, 5, 20, 100, 1000, 10000, 100000])) / mpi
    P = 2.0 * M0 * M0 + arch
    comb = 0.0; n = 2
    while n <= X:
        f = factor(n)
        if len(f) == 1:
            comb += float(mlog(int(f[0][0]))) * Acorr(mlog(n), L) / msqrt(n)
        n += 1
    W = P - 2.0 * comb
    sup = [(int(nn), float(mlog(int(factor(nn)[0][0])))) for nn in range(2, int(exp(L / 2.0)) + 1) if len(factor(nn)) == 1]
    c = {m: lam * (1.0 + 1.0 / m) / 2.0 for m, lam in sup}
    e = sum(cm / msqrt(m) * float(sigma(m, 1)) for m, cm in c.items())
    win[L] = {"M0": M0, "arch": arch, "P": P, "comb": comb, "W": W, "c": c, "e": e}
    print("L=%.0f  M0=%.4f  arch=%.4f  W=%.6f  e=%.4f  |support|=%d" %
          (L, M0, arch, W, e, len(c)), flush=True)

OUT = "sage/_out/278b_phi4_combinations_extended_tower.json"
JL = "sage/_out/278b_phi4_combinations_extended_tower.jsonl"
open(JL, "w").close()

res = {
    "meta": {"budget_sec": float(BUDGET_SEC), "all_primes_planned": [int(p) for p in ALL_PRIMES],
             "n_planned": len(ALL_PRIMES)},
    "field_content": {"n_A": int(n_A), "n_F": int(n_F), "n_s1": int(n_s1), "n_s0": int(n_s0),
                       "beta_B": float(BETA_B), "gamma_C": float(GAMMA_C), "five_twelfths": float(FIVE_TWELFTHS)},
    "window": {str(float(L)): {k: float(v) for k, v in win[L].items() if k != "c"} for L in [4.0, 5.0, 6.0]},
    "cells": [],
    "truncated": None,
    "beta_fit": None,
}

n_done = 0
for p in ALL_PRIMES:
    elapsed = time.time() - T0
    if elapsed > BUDGET_SEC:
        res["truncated"] = {"stopped_before_prime": int(p), "elapsed_s": float(elapsed), "n_done": int(n_done)}
        print("BUDGET: stopping before p=%d at elapsed=%.1fs (n_done=%d)" % (p, elapsed, n_done), flush=True)
        json.dump(res, open(OUT, "w"), indent=1)
        break
    t_p0 = time.time()
    try:
        B = BrandtModule(p); dim = int(B.dimension())
        B2 = B.hecke_matrix(2)
        w = balance_weights(B2); Dh = np.diag(np.sqrt(w)); Dhi = np.diag(1.0 / np.sqrt(w))
        A2 = np.array(matrix(RDF, B2).numpy(), dtype=float)
        S2 = 0.5 * ((Dh @ A2 @ Dhi) + (Dh @ A2 @ Dhi).T)
        lam, U = np.linalg.eigh(S2)
        npos = int(np.sum(lam > 1e-9)); nneg = int(np.sum(lam < -1e-9))
        photon_idx = int(np.argmin(np.abs(lam - 3.0)))
        J = U @ np.diag(np.sign(lam)) @ U.T
        # golden-NEGATIVE eigenspace: ALL columns matching |lam|~phi or 1/phi AND lam<0,
        # excluding photon. Basis-free regardless of internal degeneracy (a projector
        # built from ANY orthonormal basis of the same eigenspace is the SAME matrix).
        gpos_idx = [i for i in range(len(lam)) if i != photon_idx and lam[i] > 1e-9 and
                    (abs(lam[i] - PHI) < TOL or abs(lam[i] - INV_PHI) < TOL)]
        gneg_idx = [i for i in range(len(lam)) if i != photon_idx and lam[i] < -1e-9 and
                    (abs(-lam[i] - PHI) < TOL or abs(-lam[i] - INV_PHI) < TOL)]
        n_golden = len(gpos_idx) + len(gneg_idx)
        Ublock = U[:, gneg_idx] if gneg_idx else None
        for L in [4.0, 5.0, 6.0]:
            wL = win[L]; c = wL["c"]; e = wL["e"]; Wv = wL["W"]
            Z = None
            for m, cm in c.items():
                Am = np.array(matrix(RDF, B.hecke_matrix(m)).numpy(), dtype=float) * (cm / msqrt(m))
                Z = Am if Z is None else Z + Am
            Zs = 0.5 * ((Dh @ Z @ Dhi) + (Dh @ Z @ Dhi).T)
            Z2 = Zs @ Zs
            QJ = 12.0 * (float(np.trace(J @ Z2)) - e * e) / (p - 1)
            QE = 12.0 * (float(np.trace(Z2)) - e * e) / (p - 1)
            if Ublock is not None:
                Mblock = Ublock.T @ Zs @ Ublock          # basis-free: Frobenius norm invariant under
                G_raw = float(np.sum(Mblock ** 2))        # orthogonal rotation of Ublock's columns
            else:
                G_raw = 0.0
            G = 12.0 * G_raw / (p - 1)
            F1 = QJ + BETA_B * QE + GAMMA_C * G
            F2 = QJ + BETA_B * FIVE_TWELFTHS * QE + GAMMA_C * G
            F3 = QJ + BETA_B * QE + GAMMA_C * FIVE_TWELFTHS * G
            comm_resid = float(np.max(np.abs(S2 @ Zs - Zs @ S2)))
            cell = {"p": int(p), "L": float(L), "dim": dim, "npos": npos, "nneg": nneg,
                    "is_golden_census": bool(p in GOLDEN_SET), "n_golden_modes": int(n_golden),
                    "n_golden_neg": len(gneg_idx), "p_over_eL": float(p) / exp(L),
                    "Q_J": float(QJ), "Q_E": float(QE), "G": float(G), "W": float(Wv),
                    "comm_resid": comm_resid,
                    "F1_BC": float(F1), "F2_BC_b512": float(F2), "F3_BC_g56": float(F3),
                    "F1_minus_W": float(F1 - Wv), "F2_minus_W": float(F2 - Wv), "F3_minus_W": float(F3 - Wv)}
            res["cells"].append(cell)
            with open(JL, "a") as f:
                f.write(json.dumps(cell) + "\n")
        json.dump(res, open(OUT, "w"), indent=1)
        n_done += 1
        t_p1 = time.time()
        print("p=%5d dim=%4d (%d,%d) ngold=%d(neg %d) t=%.2fs  elapsed=%.1fs" %
              (p, dim, npos, nneg, n_golden, len(gneg_idx), t_p1 - t_p0, t_p1 - T0), flush=True)
    except Exception as ex:
        res["cells"].append({"p": int(p), "error": str(ex)})
        with open(JL, "a") as f:
            f.write(json.dumps({"p": int(p), "error": str(ex)}) + "\n")
        json.dump(res, open(OUT, "w"), indent=1)
        print("p=%d ERROR %s" % (p, ex), flush=True)

# ---- F4: fit beta at (p=499, L=4), hold fixed everywhere (second pass, cheap) ----
fit_cell = None
for cc in res["cells"]:
    if "error" in cc: continue
    if cc["p"] == 499 and cc["L"] == 4.0:
        fit_cell = cc; break

if fit_cell is not None and abs(fit_cell["Q_E"]) > 1e-12:
    BETA_FIT = (fit_cell["W"] - fit_cell["Q_J"] - GAMMA_C * fit_cell["G"]) / fit_cell["Q_E"]
    res["beta_fit"] = {"value": float(BETA_FIT), "fit_cell": {"p": int(499), "L": float(4.0)},
                        "Q_J": fit_cell["Q_J"], "Q_E": fit_cell["Q_E"], "G": fit_cell["G"], "W": fit_cell["W"]}
    for cc in res["cells"]:
        if "error" in cc: continue
        F4 = cc["Q_J"] + BETA_FIT * cc["Q_E"] + GAMMA_C * cc["G"]
        cc["F4_BC_fit"] = float(F4)
        cc["F4_minus_W"] = float(F4 - cc["W"])
    print("BETA_FIT (from p=499,L=4) = %.6f" % BETA_FIT, flush=True)
else:
    BETA_FIT = None
    print("BETA_FIT: p=499,L=4 cell not reached within budget -- F4 NOT computed", flush=True)

json.dump(res, open(OUT, "w"), indent=1)

# ---- summary per form, per L ----
print("\n=== summary: nonneg count / corr(p,resid) / mean|resid|/W, per form, per L ===")
forms = [("Q_J", "raw", "Q_J"), ("F1_BC", "F1", "F1_minus_W"), ("F2_BC_b512", "F2", "F2_minus_W"),
         ("F3_BC_g56", "F3", "F3_minus_W")]
if BETA_FIT is not None:
    forms.append(("F4_BC_fit", "F4", "F4_minus_W"))

summary = {}
for L in [4.0, 5.0, 6.0]:
    rows = [c for c in res["cells"] if "error" not in c and c["L"] == L]
    ps = np.array([c["p"] for c in rows], dtype=float)
    print("--- L=%.0f  (n=%d cells) ---" % (L, len(rows)))
    summary[str(L)] = {}
    for valkey, label, residkey in forms:
        if valkey == "Q_J":
            vals = np.array([c["Q_J"] - c["W"] for c in rows], dtype=float)
            raw_vals = np.array([c["Q_J"] for c in rows], dtype=float)
        else:
            if residkey not in rows[0]:
                continue
            vals = np.array([c[residkey] for c in rows], dtype=float)
            raw_vals = np.array([c[valkey] for c in rows], dtype=float)
        Wvals = np.array([c["W"] for c in rows], dtype=float)
        n_nonneg = int(np.sum(raw_vals >= -1e-9))
        corr = float(np.corrcoef(ps, vals)[0, 1]) if len(ps) > 1 else float('nan')
        mean_abs_rel = float(np.mean(np.abs(vals) / np.abs(Wvals)))
        summary[str(L)][label] = {"n_nonneg": n_nonneg, "n_total": len(rows), "corr_p_resid": corr,
                                   "mean_abs_resid_over_W": mean_abs_rel, "mean_resid": float(np.mean(vals)),
                                   "std_resid": float(np.std(vals))}
        print("  [%-4s] nonneg=%2d/%2d  corr(p,resid)=%+.3f  mean|resid|/W=%.3f  mean_resid=%+.3f" %
              (label, n_nonneg, len(rows), corr, mean_abs_rel, float(np.mean(vals))), flush=True)
res["summary"] = summary
json.dump(res, open(OUT, "w"), indent=1)

print("\ntotal wall time: %.1fs, primes done: %d/%d" % (time.time() - T0, n_done, len(ALL_PRIMES)), flush=True)
print("saved", OUT)
