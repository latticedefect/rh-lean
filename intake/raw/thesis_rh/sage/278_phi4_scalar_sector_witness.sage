"""
278_phi4_scalar_sector_witness.sage (2026-09-02, W2) -- test three candidate phi^4
dim-0-scalar-sector additions to the Born-Krein witness Q_J on the golden-prime tower
(13 primes: 23,67,107,167,191,199,251,383,461,499,677,1061,1319), L in {4,6}.
Machinery identical to 252/254 (Q_J, Q_E, W, golden-mode identification).

Field content (BTV, Ch4 script 45 sec 5 / Ch16 253): (n_A,n_F,n_s1,n_s0)=(12,48,0,36).
Candidate A: Q_A = Q_J + kappa_A*arch(L),      kappa_A = n_s0/(n_A+n_F+n_s0) = 3/8
Candidate B: Q_B = Q_J + kappa_B*Q_E,          kappa_B = n_s0/n_F = 3/4
Candidate C: Q_C = Q_J + 2*sum_{golden modes with sgn<0} z_i^2   (CPT-resign the golden pair)

Single process, no @parallel. Evaluations: 13 primes x 2 L = 26 Brandt-module cells (same
tower/loop as 254, which ran to completion; largest dim=111 at p=1319). ETA ~3-6 min (dominated
by BrandtModule(p).hecke_matrix(m) construction, same cost profile as 254). Receipts written
incrementally after every cell.
"""
import json, os
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30
os.makedirs("sage/_out", exist_ok=True)

GOLDEN = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499, 677, 1061, 1319]
PHI = (1.0 + msqrt(5.0)) / 2.0
INV_PHI = 1.0 / PHI
TOL = 0.01

# field content
n_A, n_F, n_s1, n_s0 = 12, 48, 0, 36
kappa_A = float(n_s0) / float(n_A + n_F + n_s0)   # 3/8
kappa_B = float(n_s0) / float(n_F)                 # 3/4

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

# window analytics (p-independent), identical design to 252/253/254
win = {}
for L in [4.0, 6.0]:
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
    win[L] = {"M0": M0, "P": P, "arch": arch, "comb": comb, "W": W, "c": c, "e": e}
    print("L=%.0f  M0=%.4f  arch=%.4f  P=%.4f  comb=%.4f  W=%.6f  e=%.4f" %
          (L, M0, arch, P, comb, W, e), flush=True)

OUT = "sage/_out/278_phi4_scalar_sector_witness.json"
res = {"golden": [int(p) for p in GOLDEN],
       "field_content": {"n_A": int(n_A), "n_F": int(n_F), "n_s1": int(n_s1), "n_s0": int(n_s0),
                          "kappa_A": float(kappa_A), "kappa_B": float(kappa_B)},
       "window": {str(float(L)): {"M0": float(win[L]["M0"]), "arch": float(win[L]["arch"]),
                            "P": float(win[L]["P"]), "comb": float(win[L]["comb"]),
                            "W": float(win[L]["W"]), "e": float(win[L]["e"])}
                  for L in [4.0, 6.0]},
       "cells": []}

for p in GOLDEN:
    B = BrandtModule(p); dim = int(B.dimension())
    B2 = B.hecke_matrix(2)
    w = balance_weights(B2); Dh = np.diag(np.sqrt(w)); Dhi = np.diag(1.0 / np.sqrt(w))
    A2 = np.array(matrix(RDF, B2).numpy(), dtype=float)
    S2 = 0.5 * ((Dh @ A2 @ Dhi) + (Dh @ A2 @ Dhi).T)
    lam, U = np.linalg.eigh(S2)
    npos = int(np.sum(lam > 1e-9)); nneg = int(np.sum(lam < -1e-9))
    photon_idx = int(np.argmin(np.abs(lam - 3.0)))
    J = U @ np.diag(np.sign(lam)) @ U.T
    # golden-mode indices: |lam| matches phi or 1/phi, excluding the photon
    golden_idx = [i for i in range(len(lam)) if i != photon_idx and
                  (abs(abs(lam[i]) - PHI) < TOL or abs(abs(lam[i]) - INV_PHI) < TOL)]
    for L in [4.0, 6.0]:
        wL = win[L]; c = wL["c"]; e = wL["e"]; Wv = wL["W"]; arch = wL["arch"]
        Z = None
        for m, cm in c.items():
            Am = np.array(matrix(RDF, B.hecke_matrix(m)).numpy(), dtype=float) * (cm / msqrt(m))
            Z = Am if Z is None else Z + Am
        Zs = 0.5 * ((Dh @ Z @ Dhi) + (Dh @ Z @ Dhi).T)
        Z2 = Zs @ Zs
        QJ = 12.0 * (float(np.trace(J @ Z2)) - e * e) / (p - 1)
        QE = 12.0 * (float(np.trace(Z2)) - e * e) / (p - 1)
        Ztilde = U.T @ Zs @ U
        z = np.diag(Ztilde).copy()
        offdiag = float(np.max(np.abs(Ztilde - np.diag(z))))
        # Q_cusp cross-check (should match QJ via Ward, gate ~1e-10)
        Q_cusp = 0.0
        for i in range(len(lam)):
            if i == photon_idx: continue
            s_i = 1.0 if lam[i] > 0 else -1.0
            Q_cusp += s_i * z[i] * z[i]
        QJ_from_cusp = 12.0 * Q_cusp / (p - 1)
        ward_gate = abs(QJ - QJ_from_cusp)
        # golden mode data + Candidate C correction
        golden_modes = []
        corr_C_cusp = 0.0
        for i in golden_idx:
            s_i = 1.0 if lam[i] > 0 else -1.0
            z2i = float(z[i] * z[i])
            golden_modes.append({"lam_a2": float(lam[i]), "z_f": float(z[i]), "z2": z2i, "flip": int(s_i)})
            if s_i < 0:
                corr_C_cusp += 2.0 * z2i
        QC = QJ + 12.0 * corr_C_cusp / (p - 1)
        QA = QJ + kappa_A * arch
        QB = QJ + kappa_B * QE
        cell = {"p": int(p), "L": float(L), "dim": dim, "npos": npos, "nneg": nneg,
                "n_golden_modes": len(golden_idx), "golden_modes": golden_modes,
                "Q_J": float(QJ), "Q_E": float(QE), "W": float(Wv),
                "ward_gate": float(ward_gate), "offdiag_max": offdiag,
                "Q_A": float(QA), "Q_B": float(QB), "Q_C": float(QC),
                "QJ_minus_W": float(QJ - Wv), "QA_minus_W": float(QA - Wv),
                "QB_minus_W": float(QB - Wv), "QC_minus_W": float(QC - Wv)}
        res["cells"].append(cell)
        json.dump(res, open(OUT, "w"), indent=1)
        print("p=%5d L=%.0f dim=%3d (%d,%d) ngold=%d  QJ=%+8.4f QA=%+8.4f QB=%+8.4f QC=%+8.4f  W=%+7.4f  ward_gate=%.1e" %
              (p, L, dim, npos, nneg, len(golden_idx), QJ, QA, QB, QC, Wv, ward_gate), flush=True)

print("\n=== summary: residual (Q_x - W) per candidate, both L ===")
for L in [4.0, 6.0]:
    rows = [c for c in res["cells"] if c["L"] == L]
    print("--- L=%.0f ---" % L)
    for c in rows:
        print("  p=%5d  QJ-W=%+8.4f  QA-W=%+8.4f  QB-W=%+8.4f  QC-W=%+8.4f" %
              (c["p"], c["QJ_minus_W"], c["QA_minus_W"], c["QB_minus_W"], c["QC_minus_W"]))
    import numpy as _np
    ps = _np.array([c["p"] for c in rows], dtype=float)
    for key, label in [("QJ_minus_W", "raw"), ("QA_minus_W", "A"), ("QB_minus_W", "B"), ("QC_minus_W", "C")]:
        vals = _np.array([c[key] for c in rows], dtype=float)
        std = float(_np.std(vals))
        corr = float(_np.corrcoef(ps, vals)[0, 1]) if len(ps) > 1 else float('nan')
        n_nonneg = int(_np.sum(vals >= -1e-9))
        print("    [%s] std=%.4f  corr(p,resid)=%.4f  n_nonneg_of_%d=%d" % (label, std, corr, len(vals), n_nonneg))

print("\nsaved", OUT)
