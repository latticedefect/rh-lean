"""
279_per_level_fluctuation_identity.sage (2026-09-02, W3 drive)

H-279 (registered in notes/W3_per_level_fluctuation_2026-09-02.md BEFORE this
run). Machinery = 231/240 (window, S2, resolvent bridge) + 276 (Gross/Eichler
class-number sum for Tr B_p(k)) + a NEW finite Hecke-composition routine
(hecke_mult, from the weight-2 recursion T_{l^a}T_{l^b} = sum_i l^i T_{l^{a+b-2i}},
kernel-confirmed at l=2,3 by HeckeComposition.lean's hecke_T2_sq/hecke_T3_sq)
that expands Z^2 (and S2*Z^2) into a p-INDEPENDENT Hecke combination Sum_k a_k T_k.

Per p in {101,211,499}, L in {4,6}: verify Tr(Z^2)(p) reconstructed purely from
class numbers matches the direct matrix trace; extract the exact decomposition
Tr(Z^2)(p) = (p-1)/24*S_sq + S_B/2 - C(p)/2; report Q_E's main term S_sq/2 against
266's Q_E^inf; do the same one level up for M_1 = Tr(S2 Z^2); get Q_J(p) via 240's
exact resolvent bridge and report F_p = Q_J(p) - W.
"""
import json, os
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
os.makedirs("_out", exist_ok=True)
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30

# ---------- window machinery (identical to 231/240) ----------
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
            out.append((int(n), int(f[0][0])))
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
    c = {m: float(mlog(ell)) * (1.0 + 1.0 / m) / 2.0 for m, ell in sup}
    b = {m: c[m] / msqrt(m) for m in c}
    e = sum(c[m] / msqrt(m) * float(sigma(m, 1)) for m in c)
    win[L] = {"M0": M0, "P": P, "comb": comb, "W": W, "c": c, "b": b, "e": e, "sup": sup}
    print("L=%.0f  P=%.4f comb=%.4f W=%.4f e=%.4f nsup=%d" % (L, P, comb, W, e, len(sup)), flush=True)

# ---------- Hecke composition machinery (NEW this session) ----------
def prime_power_product(ell, a, b):
    # T_{ell^a} * T_{ell^b} = sum_{i=0}^{min(a,b)} ell^i * T_{ell^{a+b-2i}}
    return {ell ** (a + b - 2 * i): QQ(ell) ** i for i in range(min(a, b) + 1)}

def hecke_mult(k1, k2):
    # returns dict {index: coeff (QQ)} for T_{k1} * T_{k2}
    f1 = dict(factor(k1)) if k1 > 1 else {}
    f2 = dict(factor(k2)) if k2 > 1 else {}
    primes = set(f1) | set(f2)
    result = {1: QQ(1)}
    for ell in primes:
        a = f1.get(ell, 0); b = f2.get(ell, 0)
        local = prime_power_product(ell, a, b)
        new_result = {}
        for idx, coeff in result.items():
            for lidx, lcoeff in local.items():
                nidx = idx * lidx
                new_result[nidx] = new_result.get(nidx, QQ(0)) + coeff * lcoeff
        result = new_result
    return result

def combo_mult(dict1, dict2):
    # (sum_i dict1[i] T_i) * (sum_j dict2[j] T_j), both already Hecke combos
    out = {}
    for k1, c1 in dict1.items():
        for k2, c2 in dict2.items():
            for idx, coeff in hecke_mult(k1, k2).items():
                out[idx] = out.get(idx, QQ(0)) + c1 * c2 * coeff
    return out

# ---------- self-check gate: (*) against Lean's kernel-checked identities ----------
# hecke_T2_sq: T_2^2 = T_4 + 2 I ;  hecke_T3_sq: T_3^2 = T_9 + 3 I
g1 = hecke_mult(2, 2)
g2 = hecke_mult(3, 3)
gate_star = (g1 == {4: QQ(1), 1: QQ(2)}) and (g2 == {9: QQ(1), 1: QQ(3)})
print("GATE (*) T_2^2=T_4+2I, T_3^2=T_9+3I via hecke_mult:", gate_star, flush=True)
assert gate_star, "Hecke recursion (*) self-check FAILED"

# ---------- Gross/Eichler class-number sum, with the S_sq/S_B/C(p) split ----------
def hur(N):
    return QQ(pari(N).qfbhclassno()) if N > 0 else QQ(0)

_hur_cache = {}
def hur_c(N):
    if N not in _hur_cache:
        _hur_cache[N] = float(hur(N))
    return _hur_cache[N]

def TrBp_split(k, p):
    # returns (total, n_zero, Bpart, Cpart) for Tr B_p(k), (k,p)=1
    s0 = Integer(4 * k).isqrt()
    total = 0.0; n_zero = 0; Bpart = 0.0; Cpart = 0.0
    s = -s0
    while s <= s0:
        N = 4 * k - s * s
        if N == 0:
            n_zero += 1
            total += float(p - 1) / 24.0
        elif N > 0:
            h = hur_c(N)
            chi = int(kronecker(-N, p))
            hp = h * (1.0 - chi) / 2.0
            total += hp
            Bpart += h / 2.0
            Cpart += h * chi / 2.0
        s += 1
    return total, n_zero, Bpart, Cpart

# ---------- build a_k for Z^2 and for S2*Z^2 (=M_1's arithmetic content) ----------
akdicts = {}
ak1dicts = {}
for L in [4.0, 6.0]:
    # b_m is irrational (log of a prime); work with python floats, not QQ
    bdict = win[L]["b"]
    ak = {}
    for m1, bm1 in bdict.items():
        for m2, bm2 in bdict.items():
            for idx, coeff in hecke_mult(m1, m2).items():
                ak[idx] = ak.get(idx, 0.0) + bm1 * bm2 * float(coeff)
    akdicts[L] = ak
    # T_2 * (sum ak T_k)
    ak1 = {}
    for k, a in ak.items():
        for idx, coeff in hecke_mult(2, k).items():
            ak1[idx] = ak1.get(idx, 0.0) + a * float(coeff)
    ak1dicts[L] = ak1
    print("L=%.0f  |support(a_k)|=%d  |support(a_k^(1))|=%d  max index=%d/%d" %
          (L, len(ak), len(ak1), max(ak), max(ak1)), flush=True)

# ---------- 266 reference numbers (for comparison only, not used in gates) ----------
QE_inf_266 = {4.0: 3.9811, 6.0: 14.606}
QJ_inf_266 = {4.0: 0.5535, 6.0: 1.944}

# ---------- Brandt matrix machinery (231/240, for the DIRECT side + Q_J resolvent) ----------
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
    assert all(v is not None for v in w)
    return np.array(w, dtype=float)

res = {"gate_star": bool(gate_star), "cells": []}
json.dump(res, open("_out/279_running.json", "w"), indent=1)

for p in [101, 211, 499]:
    B = BrandtModule(p)
    B2raw = B.hecke_matrix(2)
    w = balance_weights(B2raw)
    d_half = np.sqrt(w); Dh = np.diag(d_half); Dhi = np.diag(1.0 / d_half)
    A2 = np.array(matrix(RDF, B2raw).numpy(), dtype=float)
    S2 = 0.5 * ((Dh @ A2 @ Dhi) + (Dh @ A2 @ Dhi).T)
    lam, U = np.linalg.eigh(S2)
    min_abs_eig = float(np.min(np.abs(lam)))
    J = U @ np.diag(np.sign(lam)) @ U.T
    dim = S2.shape[0]

    # gate: T_2^2 = T_4 + 2I at the MATRIX level (dimension check)
    tr2 = float(np.trace(A2 @ A2))
    tr4 = float(B.hecke_matrix(4).trace())
    matrix_gate = abs(tr2 - (tr4 + 2.0 * dim))
    print("p=%d dim=%d matrix-gate |Tr(T2^2)-(Tr T4 + 2 dim)| = %.2e" % (p, dim, matrix_gate), flush=True)

    for L in [4.0, 6.0]:
        sup = win[L]["sup"]; b = win[L]["b"]; e = win[L]["e"]; W = win[L]["W"]
        # direct Z, Z^2, S2*Z^2 via matrices
        Zraw = None
        for m, ell in sup:
            Am = np.array(matrix(RDF, B.hecke_matrix(m)).numpy(), dtype=float) * b[m]
            Zraw = Am if Zraw is None else Zraw + Am
        Zs = 0.5 * ((Dh @ Zraw @ Dhi) + (Dh @ Zraw @ Dhi).T)
        Z2 = Zs @ Zs
        TrZ2_direct = float(np.trace(Z2))
        QE_direct = 12.0 * (TrZ2_direct - e * e) / (p - 1)
        M1_direct = float(np.trace(S2 @ Z2))

        # class-number reconstruction of Tr(Z^2)
        ak = akdicts[L]
        TrZ2_recon = 0.0
        S_sq = 0.0; S_B = 0.0; Cp = 0.0
        for k, a in ak.items():
            total, n_zero, Bpart, Cpart = TrBp_split(k, p)
            TrZ2_recon += a * total
            S_sq += a * n_zero
            S_B += a * Bpart
            Cp += a * Cpart
        QE_recon = 12.0 * (TrZ2_recon - e * e) / (p - 1)
        QE_inf_pred = S_sq / 2.0

        # class-number reconstruction of M_1 = Tr(S2 Z^2)
        ak1 = ak1dicts[L]
        M1_recon = 0.0
        for k, a in ak1.items():
            total, n_zero, Bpart, Cpart = TrBp_split(k, p)
            M1_recon += a * total

        gate_a = abs(TrZ2_direct - TrZ2_recon)
        gate_e = abs(M1_direct - M1_recon)

        # --- Q_J via 240's exact resolvent bridge ---
        zi = U.T @ Z2 @ U
        diagz = np.diag(zi)
        def F(t):
            tt = float(t)
            return float(np.sum(lam / (lam * lam + tt * tt) * diagz))
        val_a = (2.0 / mpi) * float(mpquad(F, [0, 1, 3, 10, 100, 10000]))
        target_TrJZ2 = float(np.trace(J @ Z2))
        QJ_direct = 12.0 * (target_TrJZ2 - e * e) / (p - 1)
        QJ_resolv = 12.0 * (val_a - e * e) / (p - 1)
        Fp = QJ_direct - W

        # |C(p)| <= sum_k |a_k| * sum_{N>0} H(N) = sum_k |a_k| * 2*Bpart_k (Bpart_k is p-independent)
        C_abs_bound = sum(abs(a) * TrBp_split(k, p)[2] * 2.0 for k, a in ak.items())

        cell = {"p": int(p), "L": float(L), "dim": int(dim),
                "TrZ2_direct": float(TrZ2_direct), "TrZ2_recon": float(TrZ2_recon), "gate_a_TrZ2": float(gate_a),
                "QE_direct": float(QE_direct), "QE_recon": float(QE_recon),
                "S_sq": float(S_sq), "S_B": float(S_B), "C_p": float(Cp), "QE_inf_pred": float(QE_inf_pred),
                "QE_inf_266": float(QE_inf_266[L]),
                "M1_direct": float(M1_direct), "M1_recon": float(M1_recon), "gate_e_M1": float(gate_e),
                "min_abs_eig": float(min_abs_eig),
                "target_TrJZ2": float(target_TrJZ2), "resolvent_val": float(val_a),
                "QJ_direct": float(QJ_direct), "QJ_resolv": float(QJ_resolv),
                "W": float(W), "F_p": float(Fp),
                "QJ_inf_266": float(QJ_inf_266[L]), "F_inf_266": float(QJ_inf_266[L] - W),
                "C_abs_bound": float(C_abs_bound),
                "Cp_over_bound": (float(Cp / C_abs_bound) if C_abs_bound > 0 else None)}
        res["cells"].append(cell)
        with open("_out/279_cells.jsonl", "a") as f:
            f.write(json.dumps(cell) + "\n")
        print(("p=%4d L=%.0f  TrZ2 direct=%.6f recon=%.6f (d=%.1e)  QE=%.4f/%.4f  "
               "S_sq=%.4f S_B=%.4f C(p)=%.4f QE_inf_pred=%.4f (266=%.4f)  "
               "M1 direct=%.6f recon=%.6f (d=%.1e)  "
               "QJ_direct=%.4f QJ_resolv=%.4f  W=%.4f F_p=%.4f (F_inf_266=%.4f)") %
              (p, L, TrZ2_direct, TrZ2_recon, gate_a, QE_direct, QE_recon,
               S_sq, S_B, Cp, QE_inf_pred, QE_inf_266[L],
               M1_direct, M1_recon, gate_e,
               QJ_direct, QJ_resolv, W, Fp, QJ_inf_266[L] - W), flush=True)
        json.dump(res, open("_out/279_running.json", "w"), indent=1)

# ---------- verdicts ----------
gA = max(c["gate_a_TrZ2"] for c in res["cells"])
gE = max(c["gate_e_M1"] for c in res["cells"])
gQEinf = max(abs(c["QE_inf_pred"] - c["QE_inf_266"]) for c in res["cells"])
gCbound = max((abs(c["Cp_over_bound"]) if c["Cp_over_bound"] is not None else 0.0) for c in res["cells"])
Fp_by_p_L4 = [c["F_p"] for c in res["cells"] if c["L"] == 4.0]
Fp_by_p_L6 = [c["F_p"] for c in res["cells"] if c["L"] == 6.0]

res["verdicts"] = {
    "gate_star": bool(gate_star),
    "P_W3a_max_gate": float(gA), "P_W3a_pass": bool(gA <= 1e-6),
    "P_W3e_max_gate": float(gE), "P_W3e_pass": bool(gE <= 1e-6),
    "P_W3b_max_dev": float(gQEinf), "P_W3b_pass": bool(gQEinf <= 0.01),
    "P_W3c_max_ratio": float(gCbound), "P_W3c_pass": bool(gCbound <= 1.0),
    "P_W3d_Fp_L4": [float(x) for x in Fp_by_p_L4],
    "P_W3d_Fp_L6": [float(x) for x in Fp_by_p_L6],
    "P_W3d_F_inf_266_L4": float(QJ_inf_266[4.0] - win[4.0]["W"]),
    "P_W3d_F_inf_266_L6": float(QJ_inf_266[6.0] - win[6.0]["W"]),
}
json.dump(res, open("_out/279_per_level_fluctuation_identity.json", "w"), indent=1)
print("VERDICTS:", json.dumps(res["verdicts"], indent=1), flush=True)
print("279 DONE", flush=True)
