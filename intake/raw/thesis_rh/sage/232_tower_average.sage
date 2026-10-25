"""
232_tower_average.sage (2026-08-31)

H-232 (registered in proof.md before this run): tower average of 231's
Born-Krein witness across ~20 primes, log-spaced over [101, 3001], at
L in {4, 6}. Same machinery as 231: weights by detailed balance from
B_p(2); S2 symmetrized; J = sgn(S2) via eigh; Z from the SAME c_m design
as 225/231; Q_J, Q_E, signature, ward_resid, zphot - e; dim = B.dimension().
H-232a: |mean_p Q_J - W| <= 2*SE per L. H-232b: std(Q_J) top-half primes
< std(Q_J) bottom-half primes per L. H-232c: ward gates <= 1e-12 everywhere.
"""
import json, os, time
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
os.makedirs("_out", exist_ok=True)
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30

T_START = time.time()
TIME_BUDGET_SEC = 25.0 * 60.0

# ---- machinery identical to 231_born_krein_witness.sage ----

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

def nearest_prime(n):
    n = Integer(n)
    if n.is_prime():
        return int(n)
    lo = previous_prime(n)
    hi = next_prime(n)
    return int(lo) if abs(n - lo) <= abs(hi - n) else int(hi)

# ---- prime list: log-spaced targets over [101, 3001] -> nearest prime, union with original five ----

targets = [101, 131, 171, 221, 287, 373, 485, 631, 821, 1067, 1387, 1803, 2344, 3001]
prime_set = set(nearest_prime(t) for t in targets)
prime_set |= {101, 211, 499, 1009, 2003}
primes_all = sorted(p for p in prime_set if p >= 101 and Integer(p).is_prime())

res = {"gates": {}, "cells": [], "errors": []}

# ---- window analytics: identical design to 225/231, computed once ----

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

print("PRIMES (%d): %s" % (len(primes_all), primes_all), flush=True)

qj_by_L = {4.0: {}, 6.0: {}}
truncated_at = None

for p in primes_all:
    elapsed = time.time() - T_START
    if elapsed > TIME_BUDGET_SEC:
        truncated_at = int(p)
        print("TIME BUDGET EXCEEDED (%.1f s) — truncating before p=%d" % (elapsed, p), flush=True)
        break
    try:
        B = BrandtModule(p)
        dim = int(B.dimension())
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
            cell = {"p": int(p), "L": float(L), "dim": dim, "npos": npos, "nneg": nneg,
                    "sig_excess": int(npos - nneg), "sym_resid": sym_resid,
                    "ward_resid": ward_resid, "zphot": zphot, "e": float(e),
                    "zphot_minus_e": float(zphot - e),
                    "Q_J": float(QJ), "Q_E": float(QE), "W": float(W),
                    "QJ_minus_W": float(QJ - W), "QE_minus_W": float(QE - W)}
            res["cells"].append(cell)
            qj_by_L[L][int(p)] = float(QJ)
            with open("_out/232_cells.jsonl", "a") as f:
                f.write(json.dumps(cell) + "\n")
            print("p=%5d L=%.0f dim=%4d sig=(%d,%d) ward=%.1e zphot-e=%.1e  Q_J=%9.4f  Q_E=%9.4f  W=%7.4f  QJ-W=%9.4f" %
                  (p, L, dim, npos, nneg, ward_resid, zphot - e, QJ, QE, W, QJ - W), flush=True)
    except Exception as ex:
        err = {"p": int(p), "error": str(ex)}
        res["errors"].append(err)
        with open("_out/232_cells.jsonl", "a") as f:
            f.write(json.dumps(err) + "\n")
        print("p=%5d ERROR: %s" % (p, str(ex)), flush=True)
        continue

runtime_sec = time.time() - T_START

# ---- per-L summary statistics and verdicts ----

per_L = {}
ward_ok = True
for cell in res["cells"]:
    if cell["ward_resid"] > 1e-12 or abs(cell["zphot_minus_e"]) > 1e-12:
        ward_ok = False

verdicts = {"H-232a": {}, "H-232b": {}}
for L in [4.0, 6.0]:
    Lkey = "%.1f" % float(L)
    M0, P, comb, W, c, e = win[L]
    ps_sorted = sorted(qj_by_L[L].keys())
    vals = np.array([qj_by_L[L][p] for p in ps_sorted], dtype=float)
    n = len(vals)
    mean_QJ = float(np.mean(vals)) if n > 0 else float('nan')
    std_QJ = float(np.std(vals, ddof=1)) if n > 1 else float('nan')
    SE = std_QJ / msqrt(n) if n > 1 else float('nan')
    abs_diff_over_SE = float(abs(mean_QJ - W) / SE) if n > 1 and SE > 0 else float('nan')
    half = n // 2
    bottom_ps = ps_sorted[:half]
    top_ps = ps_sorted[n - half:] if half > 0 else []
    bottom_vals = np.array([qj_by_L[L][p] for p in bottom_ps], dtype=float)
    top_vals = np.array([qj_by_L[L][p] for p in top_ps], dtype=float)
    std_bottom = float(np.std(bottom_vals, ddof=1)) if len(bottom_vals) > 1 else float('nan')
    std_top = float(np.std(top_vals, ddof=1)) if len(top_vals) > 1 else float('nan')
    per_L[Lkey] = {
        "n": n, "mean_Q_J": mean_QJ, "std_Q_J": std_QJ, "SE": SE, "W": float(W),
        "abs_mean_minus_W_over_SE": abs_diff_over_SE,
        "n_bottom": len(bottom_ps), "n_top": len(top_ps),
        "bottom_primes": bottom_ps, "top_primes": top_ps,
        "std_bottom_half": std_bottom, "std_top_half": std_top,
    }
    verdicts["H-232a"][Lkey] = bool(n > 1 and abs_diff_over_SE <= 2.0)
    verdicts["H-232b"][Lkey] = bool(len(bottom_vals) > 1 and len(top_vals) > 1 and std_top < std_bottom)
    print("L=%.0f  n=%d mean_QJ=%.4f std_QJ=%.4f SE=%.4f W=%.4f |mean-W|/SE=%.4f std_bot=%.4f std_top=%.4f" %
          (L, n, mean_QJ, std_QJ, SE, W, abs_diff_over_SE, std_bottom, std_top), flush=True)

verdicts["H-232c"] = bool(ward_ok)

summary = {
    "primes": [int(p) for p in primes_all],
    "n_primes_attempted": len(primes_all),
    "n_errors": len(res["errors"]),
    "truncated_at": truncated_at,
    "runtime_sec": float(runtime_sec),
    "per_L": per_L,
    "cells": res["cells"],
    "errors": res["errors"],
    "verdicts": verdicts,
}
json.dump(summary, open("_out/232_tower_average.json", "w"), indent=1)

print("VERDICT H-232a (|mean-W|<=2SE): L4=%s L6=%s" % (verdicts["H-232a"].get("4.0"), verdicts["H-232a"].get("6.0")), flush=True)
print("VERDICT H-232b (std_top<std_bottom): L4=%s L6=%s" % (verdicts["H-232b"].get("4.0"), verdicts["H-232b"].get("6.0")), flush=True)
print("VERDICT H-232c (ward gates<=1e-12 everywhere): %s" % verdicts["H-232c"], flush=True)
print("truncated_at=%s  n_errors=%d  runtime_sec=%.1f" % (truncated_at, len(res["errors"]), runtime_sec), flush=True)
print("232 DONE", flush=True)
