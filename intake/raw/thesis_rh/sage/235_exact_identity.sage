"""
235_exact_identity.sage (2026-08-31)

H-235 (registered in proof.md before this run, entry 2026-08-31s): exact
spectral decomposition of instrument 231's Born-Krein witness Q_J in the
JOINT Hecke eigenbasis. Machinery identical to 231/232_born_krein_witness.sage:
S2 = D^{1/2} B_p(2) D^{-1/2} symmetrized (detailed-balance weights),
J = sgn(S2) via eigh, Z = sum c_m m^{-1/2} B_p(m) symmetrized (same c_m
design as 225/231/232), Q_J = 12(Tr(J Z^2) - e^2)/(p-1).

Identity used: with S2 = U diag(lam) U^T and Ztilde = U^T Zs U,
Tr(J Z^2) = Tr(diag(sgn(lam)) Ztilde^2) = sum_i sgn(lam_i) * (Ztilde^2)_ii
          = sum_i sgn(lam_i) * sum_j Ztilde_ij^2   [EXACT similarity identity]
When S2 and Z commute exactly, Ztilde is block-diagonal on lam-eigenspaces,
so restricting the row-sum to the block (block trace) recovers the same
value; that restriction is the "z_f^2" spectral picture, z_f = diagonal
entry for a simple eigenvalue.

H-235a: RMS(|Q_corr - W|) <= RMS(|Q_J - W|)/2 over top-half primes, per L,
  where Q_corr := Q_J - M_ST, M_ST := (12/(p-1)) * (n+ - n-)_cuspidal *
  mean_f(z_f^2)_cuspidal (vertical Sato-Tate independence model).
H-235b: |corr(R, p)| < 0.4 over ALL cells per L, R := Q_corr - W.
H-235c: exactness gate -- Q_J rebuilt via matrix trace (231's formula) vs
  via the signed eigenvalue/block-trace sum; diff <= 1e-10 per cell.
"""
import json, os, time
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
os.makedirs("_out", exist_ok=True)
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30

T_START = time.time()

# ---- machinery identical to 231/232 ----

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
    assert all(v is not None for v in w), "Brandt graph disconnected at q=2"
    return np.array(w, dtype=float)

# ---- window analytics: identical design to 225/231/232, computed once ----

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
    win[L] = (M0, P, comb, W, c, e)
    print("L=%.0f  P=%.4f comb=%.4f W=%.4f e=%.4f" % (L, P, comb, W, e), flush=True)

primes_all = [101, 131, 173, 211, 283, 373, 499, 631, 821, 1009]
Ls = [4.0, 6.0]
EIG_TOL = 1.0e-6
PHOTON_TARGET = 3.0
EXACT_GATE = 1.0e-10

res = {"cells": [], "errors": []}
qj_by_L = {4.0: {}, 6.0: {}}
qcorr_by_L = {4.0: {}, 6.0: {}}
mult_report = []

for p in primes_all:
    try:
        B = BrandtModule(p)
        dim = int(B.dimension())
        B2 = B.hecke_matrix(2)
        w = balance_weights(B2)
        d_half = np.sqrt(w)
        Dh = np.diag(d_half); Dhi = np.diag(1.0 / d_half)
        A2 = np.array(matrix(RDF, B2).numpy(), dtype=float)
        S2 = Dh @ A2 @ Dhi
        sym_resid = float(np.max(np.abs(S2 - S2.T)))
        S2 = 0.5 * (S2 + S2.T)
        lam, U = np.linalg.eigh(S2)
        n = len(lam)
        sgn_lam = np.sign(lam)
        npos = int(np.sum(lam > 0)); nneg = int(np.sum(lam < 0))
        J = U @ np.diag(sgn_lam) @ U.T

        photon_idx = int(np.argmin(np.abs(lam - PHOTON_TARGET)))
        ones = d_half / np.linalg.norm(d_half)
        photon_overlap = float(abs(U[:, photon_idx] @ ones))

        order = np.argsort(lam)
        blocks = []
        cur = [int(order[0])]
        for k in range(1, n):
            if abs(lam[order[k]] - lam[order[k - 1]]) < EIG_TOL:
                cur.append(int(order[k]))
            else:
                blocks.append(cur)
                cur = [int(order[k])]
        blocks.append(cur)
        block_of = {}
        for bi, blk in enumerate(blocks):
            for idx in blk:
                block_of[idx] = bi
        photon_block = block_of[photon_idx]
        mult_blocks_here = [(float(lam[blk[0]]), len(blk)) for blk in blocks if len(blk) > 1]
        for (eigval, size) in mult_blocks_here:
            mult_report.append({"p": int(p), "eigenvalue": eigval, "block_size": size})

        for L in Ls:
            M0, P, comb, W, c, e = win[L]
            Z = None
            for m, cm in c.items():
                Am = np.array(matrix(RDF, B.hecke_matrix(m)).numpy(), dtype=float) * (cm / msqrt(m))
                Z = Am if Z is None else Z + Am
            Zs = Dh @ Z @ Dhi
            Zs = 0.5 * (Zs + Zs.T)
            ward_resid = float(np.max(np.abs(S2 @ ones - 3.0 * ones)))
            zphot_row = float(ones @ (Zs @ ones))

            # ---- 231's matrix-trace formula (reference) ----
            Z2 = Zs @ Zs
            QJ_matrix = 12.0 * (float(np.trace(J @ Z2)) - e * e) / (p - 1)
            QE_matrix = 12.0 * (float(np.trace(Z2)) - e * e) / (p - 1)

            # ---- eigenbasis transform ----
            Ztilde = U.T @ Zs @ U
            diag_z = np.diag(Ztilde).copy()
            zphot_diag = float(diag_z[photon_idx])

            # exact similarity identity: sum_i sgn(lam_i) * (Ztilde^2)_ii
            RowSumSq = np.diag(Ztilde @ Ztilde)
            spectral_full = float(np.sum(sgn_lam * RowSumSq))
            QJ_spectral_full = 12.0 * (spectral_full - e * e) / (p - 1)

            # block-trace ("z_f^2") picture: restrict row-sum to same-eigenvalue block
            offblock_max = 0.0
            block_sign = []
            block_z2 = []
            for bi, blk in enumerate(blocks):
                s_val = float(np.sign(np.mean(lam[blk])))
                sub = Ztilde[np.ix_(blk, blk)]
                bz2 = float(np.sum(sub ** 2))
                block_sign.append(s_val)
                block_z2.append(bz2)
            for bi in range(len(blocks)):
                for bj in range(bi + 1, len(blocks)):
                    sub = Ztilde[np.ix_(blocks[bi], blocks[bj])]
                    m_ = float(np.max(np.abs(sub))) if sub.size else 0.0
                    if m_ > offblock_max:
                        offblock_max = m_
            spectral_block = sum(s * z2 for s, z2 in zip(block_sign, block_z2))
            QJ_spectral_block = 12.0 * (spectral_block - e * e) / (p - 1)

            gate_full = abs(QJ_matrix - QJ_spectral_full)
            gate_block = abs(QJ_matrix - QJ_spectral_block)
            exactness_max = max(gate_full, gate_block)

            # ---- cuspidal aggregates (exclude photon block) ----
            n_plus = 0; n_minus = 0; n_zero = 0
            total_cusp_z2 = 0.0
            for bi, blk in enumerate(blocks):
                if bi == photon_block:
                    continue
                s_val = block_sign[bi]
                if s_val > 0: n_plus += len(blk)
                elif s_val < 0: n_minus += len(blk)
                else: n_zero += len(blk)
                total_cusp_z2 += block_z2[bi]
            n_cusp = n - len(blocks[photon_block])
            mean_z2_cusp = total_cusp_z2 / n_cusp if n_cusp > 0 else float('nan')
            signed_count_cusp = n_plus - n_minus
            M_ST = 12.0 * (signed_count_cusp * mean_z2_cusp) / (p - 1)

            Q_corr = QJ_matrix - M_ST

            cell = {
                "p": int(p), "L": float(L), "dim": dim, "npos": npos, "nneg": nneg,
                "sig_excess": int(npos - nneg), "sym_resid": sym_resid,
                "ward_resid": ward_resid, "zphot_row": zphot_row, "zphot_diag": zphot_diag,
                "e": float(e), "zphot_minus_e": float(zphot_row - e),
                "photon_idx": photon_idx, "photon_overlap": photon_overlap,
                "photon_block_size": len(blocks[photon_block]),
                "Q_J": float(QJ_matrix), "Q_E": float(QE_matrix), "W": float(W),
                "QJ_minus_W": float(QJ_matrix - W), "QE_minus_W": float(QE_matrix - W),
                "QJ_spectral_full": float(QJ_spectral_full),
                "QJ_spectral_block": float(QJ_spectral_block),
                "exactness_gate_full": float(gate_full),
                "exactness_gate_block": float(gate_block),
                "exactness_gate_max": float(exactness_max),
                "exactness_pass": bool(exactness_max <= EXACT_GATE),
                "offblock_max": float(offblock_max),
                "n_blocks": len(blocks), "n_mult_blocks": len(mult_blocks_here),
                "max_mult_block_size": int(max([s for (_, s) in mult_blocks_here], default=1)),
                "n_cusp": int(n_cusp), "n_plus_cusp": int(n_plus), "n_minus_cusp": int(n_minus),
                "n_zero_cusp": int(n_zero), "signed_count_cusp": int(signed_count_cusp),
                "mean_z2_cusp": float(mean_z2_cusp), "total_cusp_z2": float(total_cusp_z2),
                "M_ST": float(M_ST), "Q_corr": float(Q_corr),
                "Q_corr_minus_W": float(Q_corr - W),
            }
            res["cells"].append(cell)
            qj_by_L[L][int(p)] = float(QJ_matrix)
            qcorr_by_L[L][int(p)] = float(Q_corr)
            with open("_out/235_cells.jsonl", "a") as f:
                f.write(json.dumps(cell) + "\n")
            print("p=%5d L=%.0f dim=%4d nblk=%3d mult=%2d gate=%.2e  Q_J=%9.4f  M_ST=%9.4f  Q_corr=%9.4f  W=%7.4f  |Qcorr-W|=%9.4f" %
                  (p, L, dim, len(blocks), len(mult_blocks_here), exactness_max, QJ_matrix, M_ST, Q_corr, W, abs(Q_corr - W)), flush=True)
    except Exception as ex:
        err = {"p": int(p), "error": str(ex)}
        res["errors"].append(err)
        with open("_out/235_cells.jsonl", "a") as f:
            f.write(json.dumps(err) + "\n")
        print("p=%5d ERROR: %s" % (p, str(ex)), flush=True)
        continue

runtime_sec = time.time() - T_START

# ---- verdicts ----

per_L = {}
verdicts = {"H-235a": {}, "H-235b": {}, "H-235c": {}}
exactness_max_overall = 0.0
for cell in res["cells"]:
    if cell["exactness_gate_max"] > exactness_max_overall:
        exactness_max_overall = cell["exactness_gate_max"]

for L in Ls:
    Lkey = "%.1f" % float(L)
    M0, P, comb, W, c, e = win[L]
    ps_sorted = sorted(qj_by_L[L].keys())
    n = len(ps_sorted)
    half = n // 2
    bottom_ps = ps_sorted[:half]
    top_ps = ps_sorted[n - half:] if half > 0 else []

    qj_vals = np.array([qj_by_L[L][p] for p in ps_sorted], dtype=float)
    qcorr_vals = np.array([qcorr_by_L[L][p] for p in ps_sorted], dtype=float)

    qj_top = np.array([qj_by_L[L][p] for p in top_ps], dtype=float)
    qcorr_top = np.array([qcorr_by_L[L][p] for p in top_ps], dtype=float)

    rms_raw_top = float(np.sqrt(np.mean((qj_top - W) ** 2))) if len(qj_top) > 0 else float('nan')
    rms_corr_top = float(np.sqrt(np.mean((qcorr_top - W) ** 2))) if len(qcorr_top) > 0 else float('nan')
    ratio = rms_corr_top / rms_raw_top if rms_raw_top > 0 else float('nan')
    h235a_pass = bool(len(qj_top) > 0 and rms_corr_top <= rms_raw_top / 2.0)

    R_all = qcorr_vals - W
    p_arr = np.array(ps_sorted, dtype=float)
    if n > 1 and np.std(R_all) > 0 and np.std(p_arr) > 0:
        corr_R_p = float(np.corrcoef(R_all, p_arr)[0, 1])
    else:
        corr_R_p = float('nan')
    h235b_pass = bool(n > 1 and abs(corr_R_p) < 0.4)

    exact_this_L = [c["exactness_gate_max"] for c in res["cells"] if c["L"] == L]
    max_gate_this_L = max(exact_this_L) if exact_this_L else float('nan')
    h235c_pass = bool(max_gate_this_L <= EXACT_GATE) if exact_this_L else False

    per_L[Lkey] = {
        "n": n, "W": float(W),
        "bottom_primes": bottom_ps, "top_primes": top_ps,
        "rms_raw_top": rms_raw_top, "rms_corr_top": rms_corr_top,
        "ratio_corr_over_raw": ratio,
        "corr_R_vs_p": corr_R_p,
        "max_exactness_gate": max_gate_this_L,
    }
    verdicts["H-235a"][Lkey] = h235a_pass
    verdicts["H-235b"][Lkey] = h235b_pass
    verdicts["H-235c"][Lkey] = h235c_pass
    print("L=%.0f  RMS_raw_top=%.4f RMS_corr_top=%.4f ratio=%.4f  corr(R,p)=%.4f  max_gate=%.2e" %
          (L, rms_raw_top, rms_corr_top, ratio, corr_R_p, max_gate_this_L), flush=True)

summary = {
    "primes": [int(p) for p in primes_all],
    "n_primes": len(primes_all),
    "n_errors": len(res["errors"]),
    "runtime_sec": float(runtime_sec),
    "EIG_TOL": float(EIG_TOL), "EXACT_GATE": float(EXACT_GATE),
    "per_L": per_L,
    "verdicts": verdicts,
    "multiplicity_blocks": mult_report,
    "n_multiplicity_blocks_total": len(mult_report),
    "exactness_max_overall": float(exactness_max_overall),
    "errors": res["errors"],
}
json.dump(summary, open("_out/235_exact_identity.json", "w"), indent=1)

print("VERDICT H-235a (RMS(|Qcorr-W|)<=RMS(|Q_J-W|)/2, top-half): L4=%s L6=%s" %
      (verdicts["H-235a"].get("4.0"), verdicts["H-235a"].get("6.0")), flush=True)
print("VERDICT H-235b (|corr(R,p)|<0.4, all cells): L4=%s L6=%s" %
      (verdicts["H-235b"].get("4.0"), verdicts["H-235b"].get("6.0")), flush=True)
print("VERDICT H-235c (exactness gate<=1e-10 every cell): L4=%s L6=%s  max_overall=%.2e" %
      (verdicts["H-235c"].get("4.0"), verdicts["H-235c"].get("6.0"), exactness_max_overall), flush=True)
print("n_multiplicity_blocks_total=%d  n_errors=%d  runtime_sec=%.1f" %
      (len(mult_report), len(res["errors"]), runtime_sec), flush=True)
print("235 DONE", flush=True)
