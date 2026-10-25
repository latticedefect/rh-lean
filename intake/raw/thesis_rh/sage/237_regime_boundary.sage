"""
237_regime_boundary.sage (2026-08-31)

H-237 (registered in proof.md 2026-08-31w, before this run): THE REGIME
BOUNDARY. L = 8.0 ONLY, primes ascending {2003, 3001, 4001, 6007, 10007},
time-guarded (40 min total budget; do not start a new prime if the prior
one took > ~15 min). Reuses 234_outofsample_chambers.sage machinery
EXACTLY: window analytics (Acorr, ghat, support, win[L]), balance_weights,
J = sgn(S2), Q5 = (5/12) Q_J. Tests whether the L=8 out-of-sample failure
(234, 2026-08-31u: topQ5 = -1.51 vs W = 0.89 at 3.81 SE) is the regime
condition p >> e^L not yet satisfied (X = e^8 approx 2981, prior primes
maxed at 3001) rather than the law's death.

H-237a: Spearman rank corr of |Q5-W| against p over completed primes <= -0.6.
H-237b: at largest completed prime with p/e^8 >= 3 (p >= 8943; only 10007
  qualifies among the registered list), |Q5-W| <= 1.5; NOT-REACHED if
  truncated before 10007.
H-237c: ward <= 1e-12 at every completed cell.
"""
import json, os, time
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
os.makedirs("_out", exist_ok=True)
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30
T0 = time.time()

TOTAL_BUDGET_S = 40 * 60.0
SINGLE_PRIME_CAP_S = 15 * 60.0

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

L = 8.0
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
W_target = P - 2.0 * comb
sup = support(L)
c = {m: lam * (1.0 + 1.0 / m) / 2.0 for m, lam in sup}
e_val = sum(cm / msqrt(m) * float(sigma(m, 1)) for m, cm in c.items())
print("L=%.0f W=%.4f e=%.4f nsup=%d X=%.4f" % (L, W_target, e_val, len(c), X), flush=True)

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

def clean(o):
    if isinstance(o, dict):
        return {k: clean(v) for k, v in o.items()}
    if isinstance(o, list):
        return [clean(v) for v in o]
    if isinstance(o, bool):
        return o
    if isinstance(o, int):
        return o
    if isinstance(o, float):
        if o != o or o in (float("inf"), float("-inf")):
            return None
        return o
    if o is None or isinstance(o, str):
        return o
    # Sage numeric types (RealLiteral, RealNumber, Integer, etc.) not caught above
    try:
        fo = float(o)
        if fo != fo or fo in (float("inf"), float("-inf")):
            return None
        return fo
    except Exception:
        return str(o)

PRIMES = [2003, 3001, 4001, 6007, 10007]
EXP8 = exp(8.0)
res = {"cells": [], "truncated_at": None, "instrument": "237_regime_boundary",
       "L": 8.0, "W_target": float(W_target),
       "primes_registered": [int(pp) for pp in PRIMES]}

if os.path.exists("_out/237_cells.jsonl"):
    os.remove("_out/237_cells.jsonl")

for idx, p in enumerate(PRIMES):
    elapsed_total = time.time() - T0
    if elapsed_total > TOTAL_BUDGET_S:
        res["truncated_at"] = int(p)
        print("TRUNCATED (total budget) before p=%d, elapsed=%.1fs" % (p, elapsed_total), flush=True)
        break
    t_prime0 = time.time()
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
        for m in c.keys():
            hmat[m] = np.array(matrix(RDF, B.hecke_matrix(m)).numpy(), dtype=float)
        Z = None
        for m, cm in c.items():
            Am = hmat[m] * (cm / msqrt(m))
            Z = Am if Z is None else Z + Am
        Zs = Dh @ Z @ Dhi
        Zs = 0.5 * (Zs + Zs.T)
        QJ = 12.0 * (float(np.trace(J @ (Zs @ Zs))) - e_val * e_val) / (p - 1)
        Q5 = (5.0 / 12.0) * QJ
        t_prime = time.time() - t_prime0
        cell = {"p": int(p), "L": 8.0, "dim": int(S2.shape[0]),
                "npos": npos, "nneg": nneg, "sig_excess": int(npos - nneg),
                "ward": ward, "Q_J": float(QJ), "Q5": float(Q5),
                "W_target": float(W_target),
                "p_over_X": float(p) / float(EXP8),
                "abs_dev": float(abs(Q5 - W_target)),
                "runtime_s": float(t_prime)}
        res["cells"].append(cell)
        with open("_out/237_cells.jsonl", "a") as f:
            f.write(json.dumps(clean(cell)) + "\n")
        print("p=%6d dim=%4d sig=(%3d,%3d) exc=%+3d ward=%.2e Q_J=%9.4f Q5=%8.4f W=%.4f |dev|=%.4f p/e^8=%.3f  t=%.1fs" %
              (p, cell["dim"], npos, nneg, npos - nneg, ward, QJ, Q5, float(W_target),
               cell["abs_dev"], cell["p_over_X"], t_prime), flush=True)
    except Exception as ex:
        t_prime = time.time() - t_prime0
        errcell = {"p": int(p), "L": 8.0, "error": str(ex), "runtime_s": float(t_prime)}
        res["cells"].append(errcell)
        with open("_out/237_cells.jsonl", "a") as f:
            f.write(json.dumps(clean(errcell)) + "\n")
        print("p=%d ERROR %s (t=%.1fs)" % (p, ex, t_prime), flush=True)

    if t_prime > SINGLE_PRIME_CAP_S:
        nxt = PRIMES[idx + 1] if idx + 1 < len(PRIMES) else None
        if nxt is not None:
            res["truncated_at"] = int(nxt)
            print("TRUNCATED (single-prime cap %.0fs exceeded: %.1fs) — not starting p=%d" %
                  (SINGLE_PRIME_CAP_S, t_prime, nxt), flush=True)
        break

good = [cc for cc in res["cells"] if "error" not in cc]

def rankdata(a):
    a = np.asarray(a, dtype=float)
    order = np.argsort(a)
    ranks = np.empty(len(a), dtype=float)
    sorted_a = a[order]
    i = 0
    n = len(a)
    while i < n:
        j = i
        while j + 1 < n and sorted_a[j + 1] == sorted_a[i]:
            j += 1
        avg_rank = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg_rank
        i = j + 1
    return ranks

def spearman(xs, ys):
    if len(xs) < 2:
        return None
    rx = rankdata(xs); ry = rankdata(ys)
    if np.std(rx) == 0 or np.std(ry) == 0:
        return None
    return float(np.corrcoef(rx, ry)[0, 1])

ps_arr = [cc["p"] for cc in good]
absdev_arr = [cc["abs_dev"] for cc in good]
spear = spearman(ps_arr, absdev_arr)

H237a = {"metric": "spearman(|Q5-W|, p)", "value": spear,
         "threshold": -0.6, "n": len(good),
         "verdict": (bool(spear <= -0.6) if spear is not None else None)}
if spear is None:
    H237a["verdict"] = "NOT-COMPUTABLE"
print("H-237a: spearman(|Q5-W|,p) = %s over n=%d -> %s" %
      (str(spear), len(good), H237a["verdict"]), flush=True)

qualifying = [cc for cc in good if cc["p_over_X"] >= 3.0]
if qualifying:
    top = max(qualifying, key=lambda cc: cc["p"])
    H237b = {"p": int(top["p"]), "p_over_X": top["p_over_X"],
             "abs_dev": top["abs_dev"], "Q5": top["Q5"], "W": W_target,
             "threshold": 1.5, "verdict": bool(top["abs_dev"] <= 1.5)}
    print("H-237b: p=%d p/e^8=%.3f |Q5-W|=%.4f (thresh 1.5) -> %s" %
          (top["p"], top["p_over_X"], top["abs_dev"], H237b["verdict"]), flush=True)
else:
    H237b = {"verdict": "NOT-REACHED", "reason": "no completed prime with p/e^8 >= 3 (need p>=8943; only 10007 qualifies)"}
    print("H-237b: NOT-REACHED (no completed prime with p/e^8 >= 3)", flush=True)

ward_list = [{"p": int(cc["p"]), "ward": cc["ward"]} for cc in good]
ward_ok = all(cc["ward"] <= 1e-12 for cc in good) if good else None
H237c = {"threshold": 1e-12, "cells": ward_list,
         "verdict": (bool(ward_ok) if ward_ok is not None else "NOT-COMPUTABLE")}
print("H-237c: max ward = %s (thresh 1e-12) -> %s" %
      (str(max((cc["ward"] for cc in good), default=None)), H237c["verdict"]), flush=True)

res["verdicts"] = {"H237a": H237a, "H237b": H237b, "H237c": H237c}
res["n_completed"] = len(good)
res["runtime_s"] = float(time.time() - T0)
res = clean(res)
json.dump(res, open("_out/237_regime_boundary.json", "w"), indent=1)
print("237 DONE %.1fs (completed %d/%d primes, truncated_at=%s)" %
      (time.time() - T0, len(good), len(PRIMES), str(res["truncated_at"])), flush=True)
