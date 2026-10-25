"""
234_outofsample_chambers.sage (2026-08-31)

H-234 (registered in proof.md before this run): the 5-law out-of-sample +
chamber geometry. Per (L, p) cell: Q_J = 12(Tr(J Z^2) - e^2)/(p-1),
Q5 = (5/12) Q_J, J = sgn(S2); identical machinery to 231/232/233, no
Atkin-Lehner matrix. Levels L in {4, 5, 6, 8} (5 and 8 out-of-sample);
extended primes. Chamber label = Krein signature excess of S2.
Gates: 233-overlap reproduction at (p, L=4/6); Ward residuals.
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

LEVELS = [4.0, 5.0, 6.0, 8.0]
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
    print("L=%.0f W=%.4f e=%.4f nsup=%d" % (L, W, e, len(c)), flush=True)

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

PRIMES = [101, 131, 149, 173, 211, 223, 283, 313, 373, 419, 487, 499, 569, 631,
          733, 821, 941, 1009, 1069, 1223, 1381, 1613, 1801, 2003, 2129, 2341,
          2683, 3001]
res = {"cells": [], "truncated_at": None}
for p in PRIMES:
    if time.time() - T0 > 1100:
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
        npos = int(np.sum(lam > 0)); nneg = int(np.sum(lam < 0))
        J = U @ np.diag(np.sign(lam)) @ U.T
        ones = d_half / np.linalg.norm(d_half)
        ward = float(np.max(np.abs(S2 @ ones - 3.0 * ones)))
        hmat = {}
        for m in set(m for L in LEVELS for m in win[L][1]):
            hmat[m] = np.array(matrix(RDF, B.hecke_matrix(m)).numpy(), dtype=float)
        for L in LEVELS:
            Wv, c, e = win[L]
            Z = None
            for m, cm in c.items():
                Am = hmat[m] * (cm / msqrt(m))
                Z = Am if Z is None else Z + Am
            Zs = Dh @ Z @ Dhi
            Zs = 0.5 * (Zs + Zs.T)
            QJ = 12.0 * (float(np.trace(J @ (Zs @ Zs))) - e * e) / (p - 1)
            Q5 = (5.0 / 12.0) * QJ
            cell = {"p": int(p), "L": float(L), "dim": int(S2.shape[0]),
                    "npos": npos, "nneg": nneg, "sig_excess": int(npos - nneg),
                    "ward": ward, "Q_J": float(QJ), "Q5": float(Q5),
                    "W_target": float(Wv)}
            res["cells"].append(cell)
            with open("_out/234_cells.jsonl", "a") as f:
                f.write(json.dumps(cell) + "\n")
            print("p=%5d L=%.0f sig=(%3d,%3d) exc=%+3d  Q_J=%9.4f  Q5=%8.4f  W=%.4f" %
                  (p, L, npos, nneg, npos - nneg, QJ, Q5, Wv), flush=True)
    except Exception as ex:
        res["cells"].append({"p": int(p), "error": str(ex)})
        with open("_out/234_cells.jsonl", "a") as f:
            f.write(json.dumps({"p": int(p), "error": str(ex)}) + "\n")
        print("p=%d ERROR %s" % (p, ex), flush=True)

good = [cc for cc in res["cells"] if "error" not in cc]
summary = {}
for L in LEVELS:
    cs = [cc for cc in good if cc["L"] == L]
    if len(cs) < 6:
        continue
    Wv = win[L][0]
    ps = sorted(set(cc["p"] for cc in cs))
    top = set(ps[len(ps)//2:])
    tc = [cc for cc in cs if cc["p"] in top]
    n = len(tc)
    q5 = np.array([cc["Q5"] for cc in tc])
    mQ5 = float(np.mean(q5)); seQ5 = float(np.std(q5, ddof=1) / msqrt(n))
    dev = np.array([cc["Q_J"] - Wv for cc in cs])
    exc = np.array([cc["sig_excess"] for cc in cs], dtype=float)
    corr = float(np.corrcoef(dev, exc)[0, 1]) if np.std(exc) > 0 else 0.0
    ratios = np.array([cc["Q_J"] / Wv for cc in cs])
    tot_std = float(np.std(ratios, ddof=1))
    groups = {}
    for cc, r in zip(cs, ratios):
        groups.setdefault(cc["sig_excess"], []).append(float(r))
    ss = 0.0; ndf = 0
    for g in groups.values():
        if len(g) >= 2:
            m = sum(g) / len(g)
            ss += sum((x - m) ** 2 for x in g)
            ndf += len(g) - 1
    within_std = float(msqrt(ss / ndf)) if ndf > 0 else float("nan")
    key = "%.1f" % L
    summary[key] = {"W": Wv, "n_cells": len(cs), "n_top": n,
                    "top_mean_Q5": mQ5, "top_se_Q5": seQ5,
                    "law_pass": bool(abs(mQ5 - Wv) <= 2 * seQ5),
                    "chamber_corr": corr,
                    "total_std_ratio": tot_std, "within_std_ratio": within_std,
                    "chamber_var_pass": bool(within_std < 0.8 * tot_std) if within_std == within_std else False}
    print("L=%s W=%.4f  topQ5=%.4f(se %.4f) law=%s | corr(dev,exc)=%.3f | std tot=%.3f within=%.3f pass=%s" %
          (key, Wv, mQ5, seQ5, summary[key]["law_pass"], corr, tot_std, within_std,
           summary[key]["chamber_var_pass"]), flush=True)
res["summary"] = summary
res["runtime_s"] = float(time.time() - T0)
json.dump(res, open("_out/234_outofsample_chambers.json", "w"), indent=1)
print("234 DONE %.1fs" % (time.time() - T0), flush=True)
