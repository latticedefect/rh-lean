"""
238_constant_orbit_covariance.sage (2026-08-31)

H-238/H-239 (registered in proof.md 2026-08-31w before this run): the
constant discrimination, the reweighted Galois-orbit square, and the
tower covariance. Machinery reused VERBATIM from 231/236: window
Acorr/ghat/support, S2 = D^{1/2} B(2) D^{-1/2} symmetrized, J = sgn(S2),
Z = sum c_m m^{-1/2} B(m) symmetrized, e = Ward photon value, W = window
target. G3 = (12/(p-1))(Tr(|S2| Z^2)/3 - e^2), |S2| = J.S2 (236's
|S|-weighted candidate). G2 orbit machinery reused verbatim from 236:
exact charpoly of raw B2_exact (SAME spectrum as S2, by similarity via
D^{1/2}; documented deviation from literal dispatch wording, kept for
auditability), factor over QQ, match each numerical eigenvalue of S2 to
its irreducible factor by minimal |f(lambda)| (mpmath dps=50), photon
factor (eigenvalue ~3, linear factor) excluded. NEW here: G2prime =
(12/(p-1)) sum_orbits (sum_{f in orbit} z_f)^2 / |orbit|^2 -- the
REWEIGHTED orbit square (/|orbit|^2, distinct from 236's G2 which used
/|orbit|). L in {3,4,5,6}; L=3 support = prime powers <= e^1.5 ~ 4.48,
i.e. m in {2,3,4} (unchanged support() formula, new L value).

Verdicts (registered 2026-08-31w, implemented verbatim):
  H-238a: top-half primes {499,631,821,1009}; per L compute mean
    G3/W_target over those 4 primes; std/mean of the four L-means < 0.10.
  H-238b: pooled G3/W mean (top-half primes, all 4 L, 16 values) with
    SE; |pooled-11| vs |pooled-100/9|; verdict = closer constant ONLY IF
    the two distances differ by > 2*SE, else INDISTINGUISHABLE.
  H-238c: G2prime >= 0 at every cell (40 cells) AND top-half mean within
    3*SE of W_target at EACH L.
  H-239a: for each of the 9 consecutive prime pairs (p_i,p_{i+1}) in the
    10-prime list, corr over the 4 L values of (Q_J(p_i,L)-W_L,
    Q_J(p_{i+1},L)-W_L); mean over the 9 pairs <= -0.15.
"""
import json, os, time
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
os.makedirs("_out", exist_ok=True)
from mpmath import mp, mpc, mpf, digamma, quad as mpquad
mp.dps = 30
T0 = time.time()

CELLS_PATH = "_out/238_cells.jsonl"
SUMMARY_PATH = "_out/238_constant_orbit_covariance.json"
if os.path.exists(CELLS_PATH):
    os.remove(CELLS_PATH)

PRIMES = [101, 131, 173, 211, 283, 373, 499, 631, 821, 1009]
LEVELS = [3.0, 4.0, 5.0, 6.0]
TOPHALF_PRIMES = [499, 631, 821, 1009]  # verbatim from H-238a registration

# ---------- window machinery (verbatim from 231/236) ----------
def Acorr(t, L):
    if t < 0: t = -t
    if t >= L: return 0.0
    return sinh((L - t) / 2.0) + ((L - t) / 2.0) * cosh(t / 2.0)

def ghat(tau, L):
    from mpmath import sin as msin, cos as mcos
    a = 0.5
    num = a * sinh(a * L / 2.0) * float(mcos(tau * L / 2.0)) + tau * cosh(a * L / 2.0) * float(msin(tau * L / 2.0))
    return 2.0 * num / (a * a + tau * tau)

def support(L):
    X = exp(L / 2.0)
    out = []
    n = 2
    while n <= X:
        f = factor(n)
        if len(f) == 1:
            out.append((int(n), float(mlog(int(f[0][0])))))
        n += 1
    return out

win = {}
for L in LEVELS:
    X = exp(L)
    M0 = L / 2.0 + sinh(L / 2.0)
    def integrand(tau):
        tt = float(tau)
        k = float(digamma(mpc(0.25, tt / 2.0)).real) - mlog(mpi)
        return ghat(tt, L) ** 2 * k
    arch = float(mpquad(integrand, [0, 2, 5, 20, 100, 1000, 10000, 100000])) / mpi
    P = 2.0 * M0 * M0 + arch
    comb = 0.0
    n = 2
    while n <= X:
        f = factor(n)
        if len(f) == 1:
            comb += float(mlog(int(f[0][0]))) * Acorr(mlog(n), L) / msqrt(n)
        n += 1
    W = P - 2.0 * comb
    sup = support(L)
    c = {m: lam * (1.0 + 1.0 / m) / 2.0 for m, lam in sup}
    e = sum(cm / msqrt(m) * float(sigma(m, 1)) for m, cm in c.items())
    win[L] = (W, c, e)
    print("L=%.1f  W=%.4f  e=%.4f  support=%s" % (L, W, e, sorted(c.keys())), flush=True)

def balance_weights(B2):
    n = B2.nrows()
    w = [None] * n
    w[0] = 1.0
    queue = [0]
    while queue:
        i = queue.pop()
        for j in range(n):
            if w[j] is None and B2[i, j] != 0 and B2[j, i] != 0:
                w[j] = w[i] * float(B2[i, j]) / float(B2[j, i])
                queue.append(j)
    assert all(v is not None for v in w), "disconnected"
    return np.array(w, dtype=float)

# ---------- main loop ----------
all_cells = []
for p in PRIMES:
    B = BrandtModule(p)
    B2_exact = B.hecke_matrix(2)
    dim = B2_exact.nrows()
    w = balance_weights(B2_exact)
    Dh = np.diag(np.sqrt(w)); Dhi = np.diag(1.0 / np.sqrt(w))
    A2 = np.array(matrix(RDF, B2_exact).numpy(), dtype=float)
    S2 = Dh @ A2 @ Dhi
    sym_resid = float(np.max(np.abs(S2 - S2.T)))
    S2 = 0.5 * (S2 + S2.T)
    lam, U = np.linalg.eigh(S2)
    npos = int(np.sum(lam > 0)); nneg = int(np.sum(lam < 0))
    J = U @ np.diag(np.sign(lam)) @ U.T
    ones = np.diag(Dh) / np.linalg.norm(np.diag(Dh))
    ward_resid = float(np.max(np.abs(S2 @ ones - 3.0 * ones)))
    photon_idx = int(np.argmin(np.abs(lam - 3.0)))
    absS = J @ S2

    # ---- G2/G2prime orbit setup: exact charpoly of raw B2_exact (SAME
    # spectrum as S2, by similarity via D^{1/2}; verbatim from 236) ----
    g2_status = "OK"
    g2_obstruction = None
    orbits = None
    match_max_residual = None
    n_orbits = None
    factor_degrees = None
    try:
        alarm(60)
        cp = B2_exact.charpoly()
        Ffac = list(cp.factor())
        cancel_alarm()
        factor_degrees = sorted([int(fp.degree()) for fp, mult in Ffac], reverse=True)
        factor_coeffs = []
        for fp, mult in Ffac:
            coeffs_desc = [int(cc) for cc in reversed(fp.list())]
            factor_coeffs.append(coeffs_desc)
        mp.dps = 50
        assign = []
        residuals = []
        for i in range(dim):
            xi = mpf(float(lam[i]))
            vals = []
            for coeffs_desc in factor_coeffs:
                val = mpf(0)
                for cc in coeffs_desc:
                    val = val * xi + mpf(cc)
                vals.append(abs(val))
            fvals = [float(v) for v in vals]
            best = int(np.argmin(fvals))
            assign.append(best)
            residuals.append(fvals[best])
        mp.dps = 30
        match_max_residual = float(max(residuals))
        photon_factor = assign[photon_idx]
        orbit_map = {}
        for i in range(dim):
            if assign[i] == photon_factor:
                continue
            orbit_map.setdefault(assign[i], []).append(i)
        orbits = list(orbit_map.values())
        n_orbits = len(orbits)
    except BaseException as ex:
        cancel_alarm()
        g2_status = "FAILED-TECHNICAL"
        g2_obstruction = "charpoly/factor/match exception: %s" % str(ex)

    print("p=%5d dim=%3d sym=%.1e ward=%.1e sig=(%d,%d) g2=%s n_orbits=%s degs=%s match_resid=%s" %
          (p, dim, sym_resid, ward_resid, npos, nneg, g2_status, n_orbits,
           factor_degrees, match_max_residual), flush=True)

    for L in LEVELS:
        Wv, c, e = win[L]
        Z = None
        for m, cm in c.items():
            Am = np.array(matrix(RDF, B.hecke_matrix(m)).numpy(), dtype=float) * (cm / msqrt(m))
            Z = Am if Z is None else Z + Am
        Zs = Dh @ Z @ Dhi
        Zs = 0.5 * (Zs + Zs.T)
        Z2 = Zs @ Zs

        Q_J = float(12.0 * (float(np.trace(J @ Z2)) - e * e) / (p - 1))
        Q5 = float((5.0 / 12.0) * Q_J)

        tr_absS_Z2 = float(np.trace(absS @ Z2))
        G3 = float(12.0 * (tr_absS_Z2 / 3.0 - e * e) / (p - 1))
        G3_over_W = float(G3 / Wv) if Wv != 0 else None

        if g2_status == "OK":
            zvec = np.diag(U.T @ Zs @ U)
            s = 0.0
            for orbit in orbits:
                s_orbit = float(sum(float(zvec[i]) for i in orbit))
                s += (s_orbit ** 2) / (len(orbit) ** 2)
            G2prime = float(12.0 * s / (p - 1))
        else:
            G2prime = None

        cell = {"p": int(p), "L": float(L), "dim": int(dim),
                "npos": npos, "nneg": nneg, "sig_excess": int(npos - nneg),
                "sym_resid": sym_resid, "ward_resid": ward_resid,
                "e": float(e), "W_target": float(Wv),
                "Q_J": Q_J, "Q5": Q5,
                "G3": G3, "G3_over_W": G3_over_W,
                "G2prime": G2prime, "g2_status": g2_status,
                "g2_obstruction": g2_obstruction,
                "n_orbits": n_orbits, "factor_degrees": factor_degrees,
                "match_max_residual": match_max_residual}
        all_cells.append(cell)
        with open(CELLS_PATH, "a") as f:
            f.write(json.dumps(cell) + "\n")
        print("  p=%5d L=%.1f  Q_J=%9.4f Q5=%8.4f  G3=%9.4f G3/W=%7.4f  G2prime=%s  W=%7.4f" %
              (p, L, Q_J, Q5, G3, G3_over_W if G3_over_W is not None else float("nan"),
               ("%9.4f" % G2prime) if G2prime is not None else "  --   ", Wv), flush=True)

# ---------- summary stats ----------
def stats(vals):
    a = np.array(vals, dtype=float)
    n = len(a)
    mean = float(np.mean(a))
    if n > 1:
        se = float(np.std(a, ddof=1) / msqrt(n))
    else:
        se = float("nan")
    return mean, se, n

by_pL = {(c["p"], c["L"]): c for c in all_cells}
top_cells = [c for c in all_cells if c["p"] in TOPHALF_PRIMES]

# ---- H-238a: std/mean of the four L-means of G3/W (top-half) < 0.10 ----
L_means = {}
for L in LEVELS:
    vals = [c["G3_over_W"] for c in top_cells if c["L"] == L and c["G3_over_W"] is not None]
    m, se, n = stats(vals)
    L_means[L] = {"mean": m, "se": se, "n": n, "vals": [float(v) for v in vals]}
means_arr = np.array([L_means[L]["mean"] for L in LEVELS], dtype=float)
std_over_mean = float(np.std(means_arr, ddof=1) / abs(np.mean(means_arr)))
H238a = {
    "per_L_mean_G3_over_W": {("%.1f" % L): L_means[L] for L in LEVELS},
    "std_over_mean": std_over_mean,
    "threshold": float(0.10),
    "PASS": bool(std_over_mean < 0.10),
}

# ---- H-238b: pooled G3/W mean (top-half, all L), discriminate 11 vs 100/9 ----
pooled_vals = [c["G3_over_W"] for c in top_cells if c["G3_over_W"] is not None]
pooled_mean, pooled_se, pooled_n = stats(pooled_vals)
cand_11 = float(11.0)
cand_1009 = float(100.0) / float(9.0)
dist_11 = float(abs(pooled_mean - cand_11))
dist_1009 = float(abs(pooled_mean - cand_1009))
diff_of_distances = float(abs(dist_11 - dist_1009))
if diff_of_distances > 2.0 * pooled_se:
    verdict_238b = "beta0=11" if dist_11 < dist_1009 else "100/9"
else:
    verdict_238b = "INDISTINGUISHABLE"
H238b = {
    "pooled_mean": pooled_mean, "pooled_se": pooled_se, "pooled_n": pooled_n,
    "candidates": {"beta0=11": cand_11, "100/9": cand_1009},
    "dist_to_11": dist_11, "dist_to_100_9": dist_1009,
    "diff_of_distances": diff_of_distances,
    "two_SE": float(2.0 * pooled_se),
    "verdict": verdict_238b,
}

# ---- H-238c: G2prime nonneg every cell AND top-half mean within 3*SE at each L ----
g2p_all = [c["G2prime"] for c in all_cells if c["G2prime"] is not None]
neg_cells = [{"p": c["p"], "L": c["L"], "value": c["G2prime"]}
             for c in all_cells if c["G2prime"] is not None and c["G2prime"] < 0.0]
nonneg_all = bool(len(neg_cells) == 0)
per_L_238c = {}
within_3se_all = True
for L in LEVELS:
    vals = [c["G2prime"] for c in top_cells if c["L"] == L and c["G2prime"] is not None]
    Wv = float(win[L][0])
    m, se, n = stats(vals)
    ratio = float(abs(m - Wv) / se) if se > 0 else float("inf")
    ok = bool(ratio <= 3.0)
    within_3se_all = within_3se_all and ok
    per_L_238c["%.1f" % L] = {"mean_top": m, "se_top": se, "n_top": n, "W": Wv,
                               "abs_diff_over_SE": ratio, "within_3SE": ok}
H238c = {
    "nonneg_all_cells": nonneg_all,
    "n_cells_tested": len(g2p_all),
    "min_cell_value": float(min(g2p_all)) if g2p_all else None,
    "cells_below_zero": neg_cells,
    "per_L": per_L_238c,
    "within_3SE_all_L": bool(within_3se_all),
    "PASS": bool(nonneg_all and within_3se_all),
}

# ---- H-239a: mean consecutive-prime pair correlation over L of (Q_J - W) ----
pair_corrs = []
pair_details = []
for i in range(len(PRIMES) - 1):
    p1, p2 = PRIMES[i], PRIMES[i + 1]
    dev1 = np.array([by_pL[(p1, L)]["Q_J"] - win[L][0] for L in LEVELS], dtype=float)
    dev2 = np.array([by_pL[(p2, L)]["Q_J"] - win[L][0] for L in LEVELS], dtype=float)
    if np.std(dev1) > 0 and np.std(dev2) > 0:
        corr = float(np.corrcoef(dev1, dev2)[0, 1])
    else:
        corr = float("nan")
    pair_corrs.append(corr)
    pair_details.append({"p1": int(p1), "p2": int(p2), "corr": corr,
                          "dev1": [float(x) for x in dev1], "dev2": [float(x) for x in dev2]})
valid_corrs = [c for c in pair_corrs if not (c != c)]  # drop NaN
mean_corr = float(np.mean(valid_corrs)) if valid_corrs else float("nan")
H239a = {
    "pairs": pair_details,
    "n_pairs": len(pair_details),
    "n_valid": len(valid_corrs),
    "mean_corr": mean_corr,
    "threshold": float(-0.15),
    "PASS": bool(mean_corr <= -0.15) if valid_corrs else False,
}

runtime_s = float(time.time() - T0)
summary = {
    "primes": [int(pp) for pp in PRIMES],
    "levels": [float(L) for L in LEVELS],
    "tophalf_primes": [int(pp) for pp in TOPHALF_PRIMES],
    "W_targets": {("%.1f" % L): float(win[L][0]) for L in LEVELS},
    "H238a": H238a,
    "H238b": H238b,
    "H238c": H238c,
    "H239a": H239a,
    "n_cells": len(all_cells),
    "runtime_s": runtime_s,
}
json.dump(summary, open(SUMMARY_PATH, "w"), indent=1)
print(json.dumps({"H238a_PASS": H238a["PASS"], "H238b_verdict": H238b["verdict"],
                   "H238c_PASS": H238c["PASS"], "H239a_PASS": H239a["PASS"]}, indent=1), flush=True)
print("238 DONE %.1fs" % runtime_s, flush=True)
