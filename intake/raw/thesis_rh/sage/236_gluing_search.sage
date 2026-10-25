"""
236_gluing_search.sage (2026-08-31)

H-236 (registered in proof.md 2026-08-31s before this run): the gluing
search. Three candidate manifestly-nonnegative-by-construction (or
PSD-weighted) reglings of the 231/233 Born-Krein witness, tested against
the SAME window target W (231/233 machinery: S2 = D^{1/2} B(2) D^{-1/2}
symmetrized, J = sgn(S2), Z = sum c_m m^{-1/2} B(m) symmetrized, e = the
Ward photon value, Wm = symmetrized Atkin-Lehner hecke_matrix(p) from 233).
Candidates:
  G1 two-sheet W-block cross pairing: P+/- = (I +/- Wm)/2;
     verdict objects G1_noJ = (12/(p-1)) Tr(P+ Z P- Z),
                      G1_J   = (12/(p-1)) Tr(J P+ Z P- Z);
     also recorded (not verdict objects): diagP_corr = (12/(p-1))(Tr(P+ZP+Z)-e^2),
     diagM = (12/(p-1)) Tr(P-ZP-Z); gate diagP_raw+diagM_raw+2*cross_raw = Tr(Z^2).
  G2 Galois-orbit pairing: exact charpoly of the raw integer B(2) (its
     eigenvalues equal S2's exactly, by similarity via D^{1/2} -- NOT
     B(2).D, which is only congruent to S2 and would carry the WRONG
     spectrum; documented deviation from the literal dispatch wording,
     kept for auditability), factor over QQ, match each numerical
     eigenvalue of S2 to its irreducible factor by minimal |f(lambda)|
     (mpmath, dps=50). Photon (eigenvalue ~3, linear factor) excluded.
     z_i = diag(U^T Zs U); G2 = (12/(p-1)) sum_orbits (sum_{i in orbit} z_i)^2 / |orbit|.
  G3 |S|-weighted: |S2| = J.S2 (PSD); G3 = (12/(p-1))(Tr(|S2| Z^2)/3 - e^2).
Verdicts: (i) nonneg at every cell (any cell < -0.05*W_target = KILL);
(ii) top-half-prime mean within 3*SE of W_target at each L (KILL else).
Gates: W^2=I, W.1=1, [W,S2] and [W,Z] residuals, block-sum identity,
charpoly-factor matching residuals, S2-symmetry and Ward residuals.
"""
import json, os, time
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
os.makedirs("_out", exist_ok=True)
from mpmath import mp, mpc, mpf, digamma, quad as mpquad
mp.dps = 30
T0 = time.time()

CELLS_PATH = "_out/236_cells.jsonl"
SUMMARY_PATH = "_out/236_gluing_search.json"
if os.path.exists(CELLS_PATH):
    os.remove(CELLS_PATH)

PRIMES = [101, 131, 173, 211, 283, 373, 499, 631, 821, 1009]
GLOBAL_BUDGET_S = 480.0   # 8 min soft cap for starting new primes; 10 min hard cap on the run

# ---------- window machinery (verbatim from 231/233) ----------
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
for L in [4.0, 6.0]:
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
    print("L=%.0f W=%.4f e=%.4f" % (L, W, e), flush=True)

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
n_primes = len(PRIMES)
for idx, p in enumerate(PRIMES):
    elapsed = time.time() - T0
    if elapsed > GLOBAL_BUDGET_S:
        cell = {"p": int(p), "L": None, "status": "SKIPPED-TIME-BUDGET",
                "elapsed_s": float(elapsed)}
        all_cells.append(cell)
        with open(CELLS_PATH, "a") as f:
            f.write(json.dumps(cell) + "\n")
        print("p=%d SKIPPED (time budget %.1fs exceeded)" % (p, GLOBAL_BUDGET_S), flush=True)
        continue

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
    J = U @ np.diag(np.sign(lam)) @ U.T
    ones = np.diag(Dh) / np.linalg.norm(np.diag(Dh))
    ward_resid = float(np.max(np.abs(S2 @ ones - 3.0 * ones)))
    photon_idx = int(np.argmin(np.abs(lam - 3.0)))

    Wp_raw = B.hecke_matrix(p)
    Wm = Dh @ np.array(matrix(RDF, Wp_raw).numpy(), dtype=float) @ Dhi
    Wm = 0.5 * (Wm + Wm.T)
    gate_W2 = float(np.max(np.abs(Wm @ Wm - np.eye(dim))))
    gate_W1 = float(np.max(np.abs(Wm @ ones - ones)))
    gate_WS = float(np.max(np.abs(Wm @ S2 - S2 @ Wm)))
    Pp = 0.5 * (np.eye(dim) + Wm)
    Pm = 0.5 * (np.eye(dim) - Wm)

    # ---- G2 setup: exact charpoly of raw B2_exact (SAME spectrum as S2, by
    # similarity via D^{1/2}; NOT B2.D, which is only congruent to S2 and
    # carries a different spectrum -- documented deviation, see docstring) ----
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

    print("p=%5d dim=%3d sym=%.1e ward=%.1e gW2=%.1e gW1=%.1e gWS=%.1e g2=%s n_orbits=%s degs=%s match_resid=%s" %
          (p, dim, sym_resid, ward_resid, gate_W2, gate_W1, gate_WS, g2_status, n_orbits,
           factor_degrees, match_max_residual), flush=True)

    for L in [4.0, 6.0]:
        Wv, c, e = win[L]
        Z = None
        for m, cm in c.items():
            Am = np.array(matrix(RDF, B.hecke_matrix(m)).numpy(), dtype=float) * (cm / msqrt(m))
            Z = Am if Z is None else Z + Am
        Zs = Dh @ Z @ Dhi
        Zs = 0.5 * (Zs + Zs.T)
        gate_WZ = float(np.max(np.abs(Wm @ Zs - Zs @ Wm)))
        Z2 = Zs @ Zs
        trZ2 = float(np.trace(Z2))

        # ---- G1 ----
        cross_raw = float(np.trace(Pp @ Zs @ Pm @ Zs))
        diagP_raw = float(np.trace(Pp @ Zs @ Pp @ Zs))
        diagM_raw = float(np.trace(Pm @ Zs @ Pm @ Zs))
        crossJ_raw = float(np.trace(J @ Pp @ Zs @ Pm @ Zs))
        block_gate = float(abs(diagP_raw + diagM_raw + 2.0 * cross_raw - trZ2))
        G1_noJ = float(12.0 * cross_raw / (p - 1))
        G1_J = float(12.0 * crossJ_raw / (p - 1))
        diagP_corr = float(12.0 * (diagP_raw - e * e) / (p - 1))
        diagM_scaled = float(12.0 * diagM_raw / (p - 1))

        # ---- G3 ----
        absS = J @ S2
        tr_absS_Z2 = float(np.trace(absS @ Z2))
        G3 = float(12.0 * (tr_absS_Z2 / 3.0 - e * e) / (p - 1))

        # ---- G2 ----
        if g2_status == "OK":
            zvec = np.diag(U.T @ Zs @ U)
            s = 0.0
            for orbit in orbits:
                s_orbit = float(sum(float(zvec[i]) for i in orbit))
                s += (s_orbit ** 2) / len(orbit)
            G2 = float(12.0 * s / (p - 1))
        else:
            G2 = None

        cell = {"p": int(p), "L": float(L), "dim": int(dim),
                "sym_resid": sym_resid, "ward_resid": ward_resid,
                "gate_W2": gate_W2, "gate_W1": gate_W1, "gate_WS": gate_WS,
                "gate_WZ": gate_WZ, "block_gate": block_gate,
                "e": float(e), "W_target": float(Wv),
                "cross_raw": cross_raw, "diagP_raw": diagP_raw, "diagM_raw": diagM_raw,
                "crossJ_raw": crossJ_raw,
                "G1_noJ": G1_noJ, "G1_J": G1_J,
                "diagP_corr": diagP_corr, "diagM_scaled": diagM_scaled,
                "G3": G3,
                "G2": G2, "g2_status": g2_status, "g2_obstruction": g2_obstruction,
                "n_orbits": n_orbits, "factor_degrees": factor_degrees,
                "match_max_residual": match_max_residual}
        all_cells.append(cell)
        with open(CELLS_PATH, "a") as f:
            f.write(json.dumps(cell) + "\n")
        print("  p=%5d L=%.0f  G1_noJ=%9.4f G1_J=%9.4f G2=%s G3=%9.4f  W=%7.4f  block_gate=%.1e" %
              (p, L, G1_noJ, G1_J, ("%9.4f" % G2) if G2 is not None else "  --   ", G3, Wv, block_gate), flush=True)

# ---------- summary + kill-table ----------
def stats(vals):
    a = np.array(vals, dtype=float)
    n = len(a)
    mean = float(np.mean(a))
    if n > 1:
        se = float(np.std(a, ddof=1) / msqrt(n))
    else:
        se = float("nan")
    return mean, se, n

candidates = ["G1_noJ", "G1_J", "G2", "G3"]
valid_cells = [c for c in all_cells if "L" in c and c["L"] is not None]
kill_table = {}
for cand in candidates:
    entry = {}
    all_vals = [(c["p"], c["L"], c[cand]) for c in valid_cells if c.get(cand) is not None]
    if not all_vals:
        entry["verdict"] = "NO-DATA"
        entry["nonneg_all_cells"] = None
        kill_table[cand] = entry
        continue
    Wref = {4.0: win[4.0][0], 6.0: win[6.0][0]}
    below = [(p, L, v) for (p, L, v) in all_vals if v < -0.05 * Wref[L]]
    nonneg_all = (len(below) == 0)
    minrec = min(all_vals, key=lambda t: t[2])
    entry["nonneg_all_cells"] = bool(nonneg_all)
    entry["n_cells_tested"] = len(all_vals)
    entry["min_cell"] = {"p": int(minrec[0]), "L": float(minrec[1]), "value": float(minrec[2])}
    entry["cells_below_threshold"] = [{"p": int(p), "L": float(L), "value": float(v)} for (p, L, v) in below]
    per_L = {}
    kill_ii = False
    for L in [4.0, 6.0]:
        ps_sorted = sorted(set(c["p"] for c in valid_cells if c["L"] == L))
        tophalf = set(ps_sorted[len(ps_sorted) // 2:])
        vals_top = [c[cand] for c in valid_cells if c["L"] == L and c["p"] in tophalf and c.get(cand) is not None]
        Wv = float(win[L][0])
        if len(vals_top) >= 2:
            mean_top, se_top, n_top = stats(vals_top)
            ratio_se = float(abs(mean_top - Wv) / se_top) if se_top > 0 else float("inf")
            fails = ratio_se > 3.0
            per_L["%.1f" % L] = {"W": Wv, "n_top": int(n_top), "mean_top": float(mean_top),
                                  "se_top": float(se_top), "abs_diff_over_SE": ratio_se,
                                  "kill_ii": bool(fails)}
            kill_ii = kill_ii or fails
        else:
            per_L["%.1f" % L] = {"W": Wv, "n_top": len(vals_top), "note": "insufficient top-half data (n<2)"}
    entry["per_L"] = per_L
    if not nonneg_all:
        entry["verdict"] = "KILLED-(i)"
    elif kill_ii:
        entry["verdict"] = "KILLED-(ii)"
    else:
        n_topL = [per_L[k].get("n_top", 0) for k in per_L]
        if min(n_topL) < 2:
            entry["verdict"] = "LIVE-INSUFFICIENT-TOPHALF-DATA"
        else:
            entry["verdict"] = "LIVE"
    kill_table[cand] = entry

g2_failed = sorted(set(c["p"] for c in valid_cells if c.get("g2_status") == "FAILED-TECHNICAL"))
gates_max = {
    "sym_resid_max": float(max((c["sym_resid"] for c in valid_cells), default=float("nan"))),
    "ward_resid_max": float(max((c["ward_resid"] for c in valid_cells), default=float("nan"))),
    "gate_W2_max": float(max((c["gate_W2"] for c in valid_cells), default=float("nan"))),
    "gate_W1_max": float(max((c["gate_W1"] for c in valid_cells), default=float("nan"))),
    "gate_WS_max": float(max((c["gate_WS"] for c in valid_cells), default=float("nan"))),
    "gate_WZ_max": float(max((c["gate_WZ"] for c in valid_cells), default=float("nan"))),
    "block_gate_max": float(max((c["block_gate"] for c in valid_cells), default=float("nan"))),
    "match_max_residual_max": float(max((c["match_max_residual"] for c in valid_cells
                                          if c.get("match_max_residual") is not None), default=float("nan"))),
}

runtime_s = float(time.time() - T0)
summary = {
    "primes": [int(pp) for pp in PRIMES], "levels": [float(4.0), float(6.0)],
    "W_targets": {"4.0": float(win[4.0][0]), "6.0": float(win[6.0][0])},
    "kill_table": kill_table,
    "g2_failed_primes": g2_failed,
    "gates_max": gates_max,
    "n_cells": len(valid_cells),
    "runtime_s": runtime_s,
}
json.dump(summary, open(SUMMARY_PATH, "w"), indent=1)
print(json.dumps(kill_table, indent=1), flush=True)
print("gates_max:", json.dumps(gates_max), flush=True)
print("236 DONE %.1fs" % runtime_s, flush=True)
