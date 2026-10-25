"""
231_born_krein_witness.sage (2026-08-31)

H-231 (registered in proof.md before this run): Born-Krein pairing correction
to 225's witness. Per (L, p) cell: J = sgn(S2), S2 = D^{1/2} B_p(2) D^{-1/2}
(detailed-balance weights w_i B_ij = w_j B_ji); Z = sum c_m m^{-1/2} B_p(m)
symmetrized; Q_J = 12(Tr(J Z^2) - e^2)/(p-1) vs Q_E = 12(Tr(Z^2) - e^2)/(p-1).
Design c_m = Lambda(m) m^{-1/2} g(log m), cosh carrier (identical to 225).
Gates: S2 symmetry residual; Ward (photon eigenvalue 3, z_photon = e);
Q_E vs 225's recorded Q.
"""
import json, os
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
os.makedirs("_out", exist_ok=True)
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30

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

res = {"gates": {}, "cells": []}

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

for p in [101, 211, 499, 1009, 2003]:
    B = BrandtModule(p)
    B2 = B.hecke_matrix(2)
    w = balance_weights(B2)
    d_half = np.sqrt(w)
    Dh = np.diag(d_half)
    Dhi = np.diag(1.0 / d_half)
    A2 = np.array(matrix(RDF, B2).numpy(), dtype=float)
    S2 = Dh @ A2 @ Dhi
    sym_resid = float(np.max(np.abs(S2 - S2.T)))
    S2 = 0.5 * (S2 + S2.T)
    lam, U = np.linalg.eigh(S2)
    npos = int(np.sum(lam > 0)); nneg = int(np.sum(lam < 0))
    J = U @ np.diag(np.sign(lam)) @ U.T
    for L in [4.0, 6.0]:
        M0, P, comb, W, c, e = win[L]
        Z = None
        for m, cm in c.items():
            Am = np.array(matrix(RDF, B.hecke_matrix(m)).numpy(), dtype=float) * (cm / msqrt(m))
            Z = Am if Z is None else Z + Am
        Zs = Dh @ Z @ Dhi
        Zs = 0.5 * (Zs + Zs.T)
        ones = d_half / np.linalg.norm(d_half)
        ward_resid = float(np.max(np.abs(S2 @ ones - 3.0 * ones)))
        zphot = float(ones @ (Zs @ ones))
        Z2 = Zs @ Zs
        QE = 12.0 * (float(np.trace(Z2)) - e * e) / (p - 1)
        QJ = 12.0 * (float(np.trace(J @ Z2)) - e * e) / (p - 1)
        cell = {"p": int(p), "L": float(L), "npos": npos, "nneg": nneg,
                "sig_excess": int(npos - nneg), "sym_resid": sym_resid,
                "ward_resid": ward_resid, "zphot": zphot, "e": float(e),
                "zphot_minus_e": float(zphot - e),
                "Q_J": float(QJ), "Q_E": float(QE), "W": float(W),
                "QJ_minus_W": float(QJ - W), "QE_minus_W": float(QE - W)}
        res["cells"].append(cell)
        with open("_out/231_cells.jsonl", "a") as f:
            f.write(json.dumps(cell) + "\n")
        print("p=%5d L=%.0f sig=(%d,%d) ward=%.1e zphot-e=%.1e  Q_J=%9.4f  Q_E=%9.4f  W=%7.4f  QJ-W=%9.4f" %
              (p, L, npos, nneg, ward_resid, zphot - e, QJ, QE, W, QJ - W), flush=True)

json.dump(res, open("_out/231_born_krein_witness.json", "w"), indent=1)
print("231 DONE", flush=True)
