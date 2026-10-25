"""
252_born_krein_at_167.sage (2026-08-31) — the REAL Born-Krein witness at
p=167 (never run before; 231/235 used 101..1009). Decompose Q_J into the
cuspidal signed-Born sum. Machinery identical to 231/235.

Q_J = 12(Tr(J Z^2) - e^2)/(p-1), J=sgn(S2), S2=D^{1/2}B(2)D^{-1/2} sym,
Z = sum_m (c_m/sqrt m) B(m), c_m = Lambda(m)(1+1/m)/2. Ward: z_photon=e, so
Q_J = 12/(p-1) * Q_cusp, Q_cusp = sum_{cuspidal} sgn(a_f(2)) z_f^2
     = (fwd amplitude^2) - (bwd amplitude^2).
Cross-check 173 against 235 receipt (L4 Q_J=0.4453, L6 Q_J=-5.4469).
"""
import json, os
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30
os.makedirs("sage/_out", exist_ok=True)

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

# window analytics (p-independent), identical design to 231/235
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
    win[L] = (M0, P, comb, W, c, e)
    print("L=%.0f  P=%.4f comb=%.4f W=%.6f e=%.4f" % (L, P, comb, W, e), flush=True)

res = {"cells": []}
for p in [167, 173]:
    B = BrandtModule(p); dim = int(B.dimension())
    B2 = B.hecke_matrix(2)
    w = balance_weights(B2); d_half = np.sqrt(w)
    Dh = np.diag(d_half); Dhi = np.diag(1.0 / d_half)
    A2 = np.array(matrix(RDF, B2).numpy(), dtype=float)
    S2 = Dh @ A2 @ Dhi; sym_resid = float(np.max(np.abs(S2 - S2.T)))
    S2 = 0.5 * (S2 + S2.T)
    lam, U = np.linalg.eigh(S2)
    npos = int(np.sum(lam > 1e-9)); nneg = int(np.sum(lam < -1e-9))
    J = U @ np.diag(np.sign(lam)) @ U.T
    ones = d_half / np.linalg.norm(d_half)
    photon_idx = int(np.argmin(np.abs(lam - 3.0)))
    print("\np=%d dim=%d  S2 spectrum: npos=%d nneg=%d  photon lam=%.4f" %
          (p, dim, npos, nneg, lam[photon_idx]), flush=True)
    for L in [4.0, 6.0]:
        M0, P, comb, W, c, e = win[L]
        Z = None
        for m, cm in c.items():
            Am = np.array(matrix(RDF, B.hecke_matrix(m)).numpy(), dtype=float) * (cm / msqrt(m))
            Z = Am if Z is None else Z + Am
        Zs = Dh @ Z @ Dhi; Zs = 0.5 * (Zs + Zs.T)
        Z2 = Zs @ Zs
        QJ = 12.0 * (float(np.trace(J @ Z2)) - e * e) / (p - 1)
        QE = 12.0 * (float(np.trace(Z2)) - e * e) / (p - 1)
        Ztilde = U.T @ Zs @ U
        z = np.diag(Ztilde).copy()               # z_f (Hecke commute -> Ztilde diagonal)
        offdiag = float(np.max(np.abs(Ztilde - np.diag(z))))
        zphot = float(z[photon_idx])
        # cuspidal signed-Born sum (exclude photon)
        Q_cusp = 0.0; Q_fwd = 0.0; Q_bwd = 0.0
        modes = []
        for i in range(len(lam)):
            if i == photon_idx: continue
            s_i = 1.0 if lam[i] > 0 else -1.0
            contrib = s_i * z[i] * z[i]
            Q_cusp += contrib
            if s_i > 0: Q_fwd += z[i] * z[i]
            else: Q_bwd += z[i] * z[i]
            modes.append({"lam_a2": float(lam[i]), "z_f": float(z[i]),
                          "z2": float(z[i] * z[i]), "flip": int(s_i)})
        QJ_from_cusp = 12.0 * Q_cusp / (p - 1)      # should equal QJ (Ward cancels e^2)
        gate = abs(QJ - QJ_from_cusp)
        cell = {"p": int(p), "L": float(L), "dim": dim, "npos": npos, "nneg": nneg,
                "W": float(W), "e": float(e), "zphot": zphot, "zphot_minus_e": float(zphot - e),
                "offdiag_max": offdiag, "Q_J": float(QJ), "Q_E": float(QE),
                "Q_cusp": float(Q_cusp), "QJ_from_cusp": float(QJ_from_cusp),
                "ward_cancel_gate": float(gate),
                "Q_fwd_amp2": float(Q_fwd), "Q_bwd_amp2": float(Q_bwd),
                "QJ_minus_W": float(QJ - W), "modes": modes}
        res["cells"].append(cell)
        print("  L=%.0f  Q_J=%9.4f  Q_cusp=%9.4f (fwd=%.4f bwd=%.4f)  W=%.6f  QJ-W=%9.4f  ward_gate=%.1e zphot-e=%.1e offdiag=%.1e" %
              (L, QJ, Q_cusp, Q_fwd, Q_bwd, W, QJ - W, gate, zphot - e, offdiag), flush=True)

json.dump(res, open("sage/_out/252_born_krein_at_167.json", "w"), indent=1)

# 167 mode table
print("\n=== p=167 cuspidal modes (L=4) : a_f(2) [flip], z_f, z_f^2 ===")
for cell in res["cells"]:
    if cell["p"] == 167 and cell["L"] == 4.0:
        ms = sorted(cell["modes"], key=lambda d: d["lam_a2"])
        for md in ms:
            tag = "  <- +-phi (orbit-a)" if abs(abs(md["lam_a2"]) - 1.618) < 0.01 or abs(abs(md["lam_a2"]) - 0.618) < 0.01 else ""
            print("  a2=%+.4f flip=%+d  z_f=%+.4f  z_f^2=%.4f%s" %
                  (md["lam_a2"], md["flip"], md["z_f"], md["z2"], tag))
print("\n=== cross-check 173 vs 235 receipt (L4 Q_J=0.4453, L6 Q_J=-5.4469) ===")
for cell in res["cells"]:
    if cell["p"] == 173:
        print("  L=%.0f Q_J=%.4f (235 had %s)" % (cell["L"], cell["Q_J"], "0.4453" if cell["L"]==4.0 else "-5.4469"))
print("saved sage/_out/252_born_krein_at_167.json")
