"""
162_confluence_carrier_bench.py
The confluence carrier bench (registration in proof.md, 2026-07-03,
BEFORE this run): the full bilinear Weil Gram on the 3-span
{R = cosh(w/2)*beta, Q = cos(tau_c w)*beta, S = w*sinh(w/2)*beta}
(161's edge taper; tau_c = 0.9*pi/L, band-edge sensitivity recorded),
generalized eigenproblem against the norm Gram, minimum per-norm energy
and minimizing combination per level. Gate: W_11 reproduces receipt 161.
Numeric bench (float64), not certified. Run: sage 162_confluence_carrier_bench.py
(.py on purpose -- the Sage preparser object-poisons numpy arrays).
Data only. 2026-07-03.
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
GRID = [0.05, 0.2, 0.7, 1.1, 2.0, 3.0, 4.6, 7.0, 9.5, 12.0]
TCS = [0.9, 0.72, 1.16]  # tau_c * L / pi choices: midpoint + 98's band edges

checks = {}
data = {"tau0": TAU0, "tau_c_over_pi_L": TCS, "rows": {}}

with open(os.path.join(OUTDIR, "161_payment_pencil_bench.json")) as f:
    R161 = json.load(f)["data"]["rows"]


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


def make_span(L, tc_frac):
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
    return fns, tau_c


def run_level(L, tc_frac, full_output):
    fns, tau_c = make_span(L, tc_frac)
    x = float(np.exp(L))
    NW = 8001
    w = np.linspace(-L / 2.0, L / 2.0, NW)
    G = np.array([f(w) for f in fns])              # 3 x NW values
    scales = np.sqrt(np.trapezoid(G * G, w, axis=1))
    G = G / scales[:, None]                        # unit L2 norm each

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
    # exact evaluation per tooth (run 1 used np.interp -- the interpolation
    # noise broke the 161 concordance gate at large L; fixed to match 161)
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
    out = {"tau_c": float(tau_c), "min_eig": float(evals[0]),
           "eigs": [float(e) for e in evals]}
    if full_output:
        out.update({
            "teeth": teeth,
            "min_vec": [float(v) for v in evecs[:, 0]],
            "W11_over_N11": float(W[0, 0] / N[0, 0]),
            "W_gram": [[float(W[i, j]) for j in range(3)] for i in range(3)],
            "N_gram": [[float(N[i, j]) for j in range(3)] for i in range(3)],
            "W11_unnormalized": float(W[0, 0] * scales[0] ** 2),
            "min_over_exp_half_L": float(evals[0] / np.exp(L / 2.0)),
        })
    return out


rows = {}
for L in GRID:
    r = run_level(L, TCS[0], True)
    r["edges"] = [run_level(L, tc, False)["min_eig"] for tc in TCS[1:]]
    key = "%.2f" % L
    r161 = R161[key]["W"]
    r["gate_161_reldev"] = abs(r["W11_unnormalized"] - r161) / abs(r161)
    rows[key] = r
    print("  L=%-5.2f teeth=%-5d  minEig=%+.6e  R-mode=%+.6e  ratio=%.3f  "
          "vec=[%+.3f %+.3f %+.3f]  gate=%.1e" %
          (L, r["teeth"], r["min_eig"], r["W11_over_N11"],
           r["min_eig"] / r["W11_over_N11"] if r["W11_over_N11"] != 0 else float("nan"),
           r["min_vec"][0], r["min_vec"][1], r["min_vec"][2],
           r["gate_161_reldev"]), flush=True)
data["rows"] = rows

scale_tol = [abs(rows[k]["eigs"][-1]) * 1e-8 for k in rows]
checks["GATE W11 reproduces receipt 161 (rel < 1e-4, all L)"] = \
    bool(all(rows[k]["gate_161_reldev"] < 1e-4 for k in rows))
checks["P-162a min generalized eigenvalue >= -1e-8*scale at every L"] = \
    bool(all(rows[k]["min_eig"] >= -abs(rows[k]["eigs"][-1]) * 1e-8
             for k in rows))
checks["P-162b confluence min <= R-mode/3 at every L >= 1"] = \
    bool(all(rows[k]["min_eig"] <= rows[k]["W11_over_N11"] / 3.0
             for k in rows if rows[k]["tau_c"] * 0 + float(k) >= 1.0))

data["runtime_seconds"] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for kk, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", kk))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data["runtime_seconds"]))
with open(os.path.join(OUTDIR, "162_confluence_carrier_bench.json"), "w") as f:
    json.dump({"checks": checks, "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/162_confluence_carrier_bench.json")
