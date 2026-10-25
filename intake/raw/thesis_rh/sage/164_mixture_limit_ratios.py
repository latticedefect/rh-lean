"""
164_mixture_limit_ratios.py
The mixture-limit ratio bench (registration in proof.md, 2026-07-04,
BEFORE this run): the confluence minimizer's scale-free coefficient
ratios (c_R/c_Q, c_Q/c_S, c_R/c_S) tracked along a deeper L-grid
(162's pipeline: unit-L2 {R, Q, S} under the 161 edge taper, generalized
eigenproblem (W, N), sign pinned by c_Q > 0), Richardson-extrapolated,
tested against the DECLARED golden candidate set vs the rational null.
Numeric bench (float64). Run: sage 164_mixture_limit_ratios.py
Data only. 2026-07-04.
"""
from sage.all import prime_powers, factor
import numpy as np
from scipy.linalg import eigh
import json, os, time

try:
    from scipy.special import psi as _psi
    _ = complex(_psi(0.25 + 0.5j))
    def digamma_c(z):
        return _psi(z)
except Exception:
    import mpmath as _mp
    def digamma_c(z):
        return complex(_mp.digamma(z))

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

TAU0 = 6.289835988836902
GRID = [7.0, 9.5, 12.0, 13.5, 15.0]
PHI = (1.0 + np.sqrt(5.0)) / 2.0
GOLDEN = {}
for k in range(-2, 3):
    GOLDEN["phi^%d" % k] = PHI ** k
    GOLDEN["-phi^%d" % k] = -PHI ** k
for k in range(-1, 2):
    GOLDEN["sqrt5*phi^%d" % k] = np.sqrt(5.0) * PHI ** k
    GOLDEN["-sqrt5*phi^%d" % k] = -np.sqrt(5.0) * PHI ** k
NULL = {}
for q in [1.0, 0.5, 1.5, 2.0, 3.0]:
    NULL["%+g" % q] = q
    NULL["%+g" % -q] = -q

checks = {}
data = {"tau0": TAU0, "grid": GRID, "rows": {}}


def k_arch(tau):
    tau = np.asarray(tau, dtype=float)
    vals = np.array([digamma_c(0.25 + 0.5j * t).real
                     for t in np.atleast_1d(tau)])
    return vals - np.log(np.pi)


def smooth_step(t):
    t = np.clip(np.asarray(t, dtype=float), 0.0, 1.0)
    out = np.zeros_like(t)
    inner = (t > 0) & (t < 1)
    ti = t[inner]
    a = np.exp(-1.0 / ti)
    b = np.exp(-1.0 / (1.0 - ti))
    out[inner] = a / (a + b)
    out[t >= 1] = 1.0
    return out


def run_level(L, tc_frac=0.9):
    delta = min(L / 4.0, 0.25)
    r_in, r_out = L / 2.0 - delta, L / 2.0
    tau_c = tc_frac * np.pi / L

    def beta(w):
        return smooth_step((r_out - np.abs(w)) / (r_out - r_in))

    fns = [
        lambda w: np.cosh(np.asarray(w) / 2.0) * beta(w),
        lambda w: np.cos(tau_c * np.asarray(w)) * beta(w),
        lambda w: np.asarray(w) * np.sinh(np.asarray(w) / 2.0) * beta(w),
    ]
    x = float(np.exp(L))
    NW = 8001
    w = np.linspace(-L / 2.0, L / 2.0, NW)
    G = np.array([f(w) for f in fns])
    scales = np.sqrt(np.trapezoid(G * G, w, axis=1))
    G = G / scales[:, None]

    N = np.array([[np.trapezoid(G[i] * G[j], w) for j in range(3)]
                  for i in range(3)])
    M0 = np.array([np.trapezoid(G[i] * np.exp(-w / 2.0), w)
                   for i in range(3)])
    POLE = 2.0 * np.outer(M0, M0)

    t_near = np.linspace(0.0, TAU0, 1401)
    t_far1 = np.linspace(TAU0, 60.0, 2400)
    t_far2 = np.geomspace(60.0, 3000.0, 1600)

    def gram_arch(ts):
        kv = k_arch(ts)
        D = np.array([[np.trapezoid(G[i] * np.cos(t * w), w) for t in ts]
                      for i in range(3)])
        return np.array([[np.trapezoid(D[i] * D[j] * kv, ts)
                          for j in range(3)] for i in range(3)])

    ARCH = (gram_arch(t_near) + gram_arch(t_far1) + gram_arch(t_far2)) / np.pi

    COMB = np.zeros((3, 3))
    teeth = 0
    for n in prime_powers(2, int(np.floor(x)) + 1):
        n = int(n)
        t = float(np.log(n))
        if t >= L:
            continue
        lam = float(np.log(int(factor(n)[0][0])))
        wg = np.linspace(-L / 2.0, L / 2.0 - t, 2001)
        vals = [f(wg) / s for f, s in zip(fns, scales)]
        vals_sh = [f(wg + t) / s for f, s in zip(fns, scales)]
        A = np.array([[np.trapezoid(vals[i] * vals_sh[j], wg)
                       for j in range(3)] for i in range(3)])
        COMB += lam / np.sqrt(float(n)) * 0.5 * (A + A.T)
        teeth += 1

    W = POLE + ARCH - 2.0 * COMB
    W = 0.5 * (W + W.T)
    evals, evecs = eigh(W, N)
    v = evecs[:, 0]
    if v[1] < 0:
        v = -v
    return {"L": L, "teeth": teeth, "min_eig": float(evals[0]),
            "coeffs": [float(c) for c in v],
            "ratios": {"R_over_Q": float(v[0] / v[1]),
                       "Q_over_S": float(v[1] / v[2]),
                       "R_over_S": float(v[0] / v[2])}}


rows = {}
for L in GRID:
    t1 = time.time()
    r = run_level(L)
    rows["%.2f" % L] = r
    print("  L=%-5.2f teeth=%-6d minEig=%+.3e  c=[%+.4f %+.4f %+.4f]  "
          "R/Q=%+.5f Q/S=%+.5f R/S=%+.5f  (%.0fs)" %
          (L, r["teeth"], r["min_eig"], *r["coeffs"],
           r["ratios"]["R_over_Q"], r["ratios"]["Q_over_S"],
           r["ratios"]["R_over_S"], time.time() - t1), flush=True)
data["rows"] = rows

# convergence + Richardson extrapolation on each ratio
keys = ["R_over_Q", "Q_over_S", "R_over_S"]
Ls = [float(k) for k in sorted(rows, key=float)]
conv_ok, extraps = True, {}
for kk in keys:
    seq = [rows["%.2f" % L]["ratios"][kk] for L in Ls]
    deltas = [abs(seq[i + 1] - seq[i]) for i in range(len(seq) - 1)]
    monotone = all(deltas[i + 1] < deltas[i] for i in range(len(deltas) - 1))
    conv_ok = conv_ok and monotone
    # geometric-sequence Richardson: r_inf ~ r_n + d_n^2/(d_{n-1} - d_n)
    d1, d0 = seq[-1] - seq[-2], seq[-2] - seq[-3]
    if abs(d0 - d1) > 1e-15:
        r_inf = seq[-1] + d1 * d1 / (d0 - d1)
        err = abs(d1 * d1 / (d0 - d1))
    else:
        r_inf, err = seq[-1], abs(d1)
    extraps[kk] = {"sequence": seq, "deltas": deltas, "monotone": monotone,
                   "extrapolated": float(r_inf), "err_est": float(err)}
    print("  %s: seq %s -> extrap %+.5f +- %.1e (monotone-conv: %s)" %
          (kk, ["%+.4f" % s for s in seq], r_inf, err, monotone), flush=True)
data["extrapolation"] = extraps

checks["P-164a ratios converge (deltas monotone decreasing)"] = bool(conv_ok)

# candidate test: golden set vs rational null, tolerance 3*err
signature, table = True, {}
for kk in keys:
    r_inf, err = extraps[kk]["extrapolated"], extraps[kk]["err_est"]
    tol = 3.0 * max(err, 1e-6)
    gold = min(GOLDEN.items(), key=lambda kv: abs(kv[1] - r_inf))
    null = min(NULL.items(), key=lambda kv: abs(kv[1] - r_inf))
    ghit = abs(gold[1] - r_inf) <= tol
    nhit = abs(null[1] - r_inf) <= tol
    table[kk] = {"extrapolated": r_inf, "tol": tol,
                 "best_golden": gold[0], "golden_dev": abs(gold[1] - r_inf),
                 "best_null": null[0], "null_dev": abs(null[1] - r_inf),
                 "golden_within_tol": bool(ghit),
                 "null_within_tol": bool(nhit)}
    print("  %s extrap %+.5f: golden %s (dev %.2e) | null %s (dev %.2e) "
          "| tol %.2e" % (kk, r_inf, gold[0], abs(gold[1] - r_inf),
                          null[0], abs(null[1] - r_inf), tol), flush=True)
    signature = signature and ghit and (abs(gold[1] - r_inf) < abs(null[1] - r_inf))
data["candidate_table"] = table
checks["P-164b golden signature (golden within tol AND beats null, all ratios)"] = \
    bool(signature)
checks["P-164c min_eig > 0 at every depth (Stability probe)"] = \
    bool(all(rows[k]["min_eig"] > 0 for k in rows))

data["runtime_seconds"] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for kk, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", kk))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data["runtime_seconds"]))
with open(os.path.join(OUTDIR, "164_mixture_limit_ratios.json"), "w") as f:
    json.dump({"checks": checks, "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/164_mixture_limit_ratios.json")
