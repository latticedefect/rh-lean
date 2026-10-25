"""
233_entropy_pair_witness.sage (2026-08-31)

H-233 (registered in proof.md before this run): entropy-corrected witness.
Per (L, p) cell, machinery identical to 231/232: J = sgn(S2); Z symmetrized;
Q_J = 12(Tr(J Z^2) - e^2)/(p-1). New: Q5 = (5/12) Q_J (H-233a rescale);
W = symmetrized Atkin-Lehner T_p, Q_JW = 12(Tr(J W Z^2) - e^2)/(p-1)
(H-233b joint pair); W=+-1 sector split traces. Gates: W^2 = I, W*1 = 1,
[W,S2] and [W,Z] residuals, 232 overlap reproduction.
"""
import json, os, time
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
os.makedirs("_out", exist_ok=True)
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30
T0 = time.time()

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

PRIMES = [101, 131, 173, 211, 223, 283, 373, 487, 499, 631, 821, 1009, 1069, 1381, 1801, 2003, 2341, 3001]
res = {"cells": [], "truncated_at": None}
for p in PRIMES:
    if time.time() - T0 > 1200:
        res["truncated_at"] = int(p)
        print("TRUNCATED before p=%d" % p, flush=True)
        break
    try:
        B = BrandtModule(p)
        B2 = B.hecke_matrix(2)
        w = balance_weights(B2)
        d_half = np.sqrt(w); Dh = np.diag(d_half); Dhi = np.diag(1.0 / d_half)
        S2 = Dh @ np.array(matrix(RDF, B2).numpy(), dtype=float) @ Dhi
        S2 = 0.5 * (S2 + S2.T)
        lam, U = np.linalg.eigh(S2)
        J = U @ np.diag(np.sign(lam)) @ U.T
        Wp_raw = B.hecke_matrix(p)
        Wm = Dh @ np.array(matrix(RDF, Wp_raw).numpy(), dtype=float) @ Dhi
        Wm = 0.5 * (Wm + Wm.T)
        gate_W2 = float(np.max(np.abs(Wm @ Wm - np.eye(Wm.shape[0]))))
        ones = d_half / np.linalg.norm(d_half)
        gate_W1 = float(np.max(np.abs(Wm @ ones - ones)))
        gate_WS = float(np.max(np.abs(Wm @ S2 - S2 @ Wm)))
        nWm = int(np.sum(np.linalg.eigvalsh(Wm) < 0))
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
            QJ = 12.0 * (float(np.trace(J @ Z2)) - e * e) / (p - 1)
            Q5 = (5.0 / 12.0) * QJ
            QJW = 12.0 * (float(np.trace(J @ Wm @ Z2)) - e * e) / (p - 1)
            Pm = 0.5 * (np.eye(Wm.shape[0]) - Wm)
            tr_minus = 12.0 * float(np.trace(J @ Z2 @ Pm)) / (p - 1)
            cell = {"p": int(p), "L": float(L), "dim": int(Wm.shape[0]),
                    "gate_W2": gate_W2, "gate_W1": gate_W1,
                    "gate_WS": gate_WS, "gate_WZ": gate_WZ,
                    "n_Wminus": nWm,
                    "Q_J": float(QJ), "Q5": float(Q5), "Q_JW": float(QJW),
                    "tr_minus_sector": float(tr_minus), "W_target": float(Wv)}
            res["cells"].append(cell)
            with open("_out/233_cells.jsonl", "a") as f:
                f.write(json.dumps(cell) + "\n")
            print("p=%5d L=%.0f gW2=%.1e gW1=%.1e gWS=%.1e gWZ=%.1e nW-=%3d  Q_J=%8.4f Q5=%8.4f Q_JW=%8.4f trM=%8.4f Wt=%.4f" %
                  (p, L, gate_W2, gate_W1, gate_WS, gate_WZ, nWm, QJ, Q5, QJW, tr_minus, Wv), flush=True)
    except Exception as ex:
        res["cells"].append({"p": int(p), "error": str(ex)})
        with open("_out/233_cells.jsonl", "a") as f:
            f.write(json.dumps({"p": int(p), "error": str(ex)}) + "\n")
        print("p=%d ERROR %s" % (p, ex), flush=True)

good = [cc for cc in res["cells"] if "error" not in cc]
summary = {}
for L in [4.0, 6.0]:
    cells = [cc for cc in good if cc["L"] == L]
    Wv = win[L][0]
    ps = sorted(set(cc["p"] for cc in cells))
    tophalf = set(ps[len(ps)//2:])
    top = [cc for cc in cells if cc["p"] in tophalf]
    def stats(vals):
        a = np.array(vals, dtype=float)
        return float(np.mean(a)), float(np.std(a, ddof=1)), float(np.std(a, ddof=1)/msqrt(len(a)))
    mQJ, sQJ, seQJ = stats([cc["Q_J"] for cc in top])
    mQ5, sQ5, seQ5 = stats([cc["Q5"] for cc in top])
    mQJW, sQJW, seQJW = stats([cc["Q_JW"] for cc in top])
    ratios = [cc["Q_J"] / Wv for cc in top]
    mR, sR, _ = stats(ratios)
    key = "%.1f" % L
    summary[key] = {
        "W": Wv, "n_top": len(top),
        "top_mean_QJ": mQJ, "top_se_QJ": seQJ,
        "top_mean_Q5": mQ5, "top_se_Q5": seQ5,
        "top_mean_QJW": mQJW, "top_se_QJW": seQJW,
        "ratio_mean": mR, "ratio_std": sR,
        "H233a": bool(abs(mQ5 - Wv) <= 2 * seQ5),
        "H233b": bool(abs(mQJW - Wv) < abs(mQJ - Wv)),
        "H233c": bool(sR < 0.35 * mR)}
    print("L=%s  W=%.4f  topQJ=%.4f(se %.4f)  topQ5=%.4f(se %.4f)  topQJW=%.4f(se %.4f)  ratio=%.3f(std %.3f)  a=%s b=%s c=%s" %
          (key, Wv, mQJ, seQJ, mQ5, seQ5, mQJW, seQJW, mR, sR,
           summary[key]["H233a"], summary[key]["H233b"], summary[key]["H233c"]), flush=True)
res["summary"] = summary
res["runtime_s"] = float(time.time() - T0)
json.dump(res, open("_out/233_entropy_pair_witness.json", "w"), indent=1)
print("233 DONE %.1fs" % (time.time() - T0), flush=True)
