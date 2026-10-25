"""
161_payment_pencil_bench.py
The payment-pencil bench (registration in proof.md, 2026-07-03, BEFORE
this run): W_x(d) computed directly for the edge-tapered mirror mode
d = cosh(w/2)*beta (beta = smooth transition bump, flat to L/2 - delta,
zero at L/2, delta = min(L/4, 1/4)), on an L-grid spanning the three
regimes, against the three hand bounds (pole lower, near upper, comb
upper) and the exact identity ||d||^2 <= M0. Numeric bench (float64,
~1e-8), not certified. tau0 from receipt 159. Data only. 2026-07-03.
"""
from sage.all import prime_powers, factor
import numpy as np
import json, os, time

# NOTE: .py on purpose -- the preparser object-poisons numpy arrays (161 run 1)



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
EULER_GAMMA = 0.5772156649015328606
K0_ABS = EULER_GAMMA + 3 * np.log(2.0) + np.pi / 2 + np.log(np.pi)
C_RS = 1.03883
GRID = [0.05, 0.2, 0.7, 1.1, 2.0, 3.0, 4.6, 7.0, 9.5, 12.0]

checks = {}
data = {"tau0": TAU0, "k0_abs": float(K0_ABS), "c_rs": C_RS, "rows": {}}


def k_arch(tau):
    tau = np.asarray(tau, dtype=float)
    vals = np.array([digamma_c(0.25 + 0.5j * t).real for t in np.atleast_1d(tau)])
    return vals - np.log(np.pi)


def smooth_step(t):
    # Real.smoothTransition: exp(-1/t) / (exp(-1/t) + exp(-1/(1-t))) on (0,1)
    t = np.clip(np.asarray(t, dtype=float), 0.0, 1.0)
    out = np.zeros_like(t)
    inner = (t > 0) & (t < 1)
    ti = t[inner]
    a = np.exp(-1.0 / ti)
    b = np.exp(-1.0 / (1.0 - ti))
    out[inner] = a / (a + b)
    out[t >= 1] = 1.0
    return out


def make_mode(L):
    delta = min(L / 4.0, 0.25)
    r_in = L / 2.0 - delta
    r_out = L / 2.0

    def beta(w):
        return smooth_step((r_out - np.abs(w)) / (r_out - r_in))

    def d(w):
        return np.cosh(np.asarray(w) / 2.0) * beta(w)

    return d, beta, delta, r_in, r_out


def run_level(L):
    d, beta, delta, r_in, r_out = make_mode(L)
    x = float(np.exp(L))
    NW = 8001
    w = np.linspace(-L / 2.0, L / 2.0, NW)
    dw = w[1] - w[0]
    dvals = d(w)
    bvals = beta(w)
    ch2 = np.cosh(w / 2.0) ** 2

    M0 = float(np.trapezoid(dvals * np.exp(-w / 2.0), w))
    M0_even = float(np.trapezoid(ch2 * bvals, w))
    nrm2 = float(np.trapezoid(dvals ** 2, w))

    # cosine transform on tau grids
    def Dhat(taus):
        return np.array([np.trapezoid(dvals * np.cos(t * w), w) for t in taus])

    t_near = np.linspace(0.0, TAU0, 1401)
    Dn = Dhat(t_near)
    kn = k_arch(t_near)
    near = float(np.trapezoid(Dn ** 2 * kn, t_near) / np.pi)

    t_far1 = np.linspace(TAU0, 60.0, 2400)
    t_far2 = np.geomspace(60.0, 3000.0, 1600)
    Df1, Df2 = Dhat(t_far1), Dhat(t_far2)
    kf1, kf2 = k_arch(t_far1), k_arch(t_far2)
    far = float((np.trapezoid(Df1 ** 2 * kf1, t_far1)
                 + np.trapezoid(Df2 ** 2 * kf2, t_far2)) / np.pi)
    tail_probe = float(abs(Df2[-1]) ** 2 * kf2[-1] * 3000.0)

    # comb: prime powers n <= x with log n < L
    comb = 0.0
    teeth = 0
    for n in prime_powers(2, int(np.floor(x)) + 1):
        n = int(n)
        t = float(np.log(n))
        if t >= L:
            continue
        lam = float(np.log(int(factor(n)[0][0])))
        wlo, whi = -L / 2.0, L / 2.0 - t
        wg = np.linspace(wlo, whi, 2001)
        acorr = float(np.trapezoid(d(wg) * d(wg + t), wg))
        comb += lam * acorr / np.sqrt(float(n))
        teeth += 1

    W = 2.0 * M0 ** 2 + near + far - 2.0 * comb

    # hand bounds
    pole_lb = 2.0 * ((L / 2.0 - delta) + np.sinh(L / 2.0 - delta)) ** 2
    # k0_abs * ||d||^2: the cosine transform of an even window IS the
    # full Fourier transform, so int_0^inf Dhat^2 = pi * ||d||^2 (run 1
    # of this bench caught a /2 Plancherel slip in the registered bound)
    near_ub = K0_ABS * nrm2
    comb_ub = (np.exp(L / 2.0) / 2.0) * (L + C_RS) \
        + (C_RS / 4.0) * (np.exp(L) - 1.0) + (L / 4.0) * (L + C_RS)

    return {
        "L": L, "x": x, "delta": delta, "teeth": teeth,
        "M0": M0, "M0_even_identity_dev": abs(M0 - M0_even) / max(abs(M0), 1e-30),
        "norm2": nrm2, "norm2_le_M0": bool(nrm2 <= M0 * (1 + 1e-9)),
        "near": near, "far": far, "far_tail_probe": tail_probe,
        "comb": comb, "W": W,
        "pole_term": 2.0 * M0 ** 2,
        "pole_lb": float(pole_lb),
        "pole_lb_holds": bool(pole_lb <= 2.0 * M0 ** 2 * (1 + 1e-9)),
        "near_ub": float(near_ub),
        "near_ub_holds": bool(abs(near) <= near_ub * (1 + 1e-9)),
        "comb_ub": float(comb_ub),
        "comb_ub_holds": bool(comb <= comb_ub * (1 + 1e-9)),
        "crude_ledger": float(pole_lb - near_ub - 2.0 * comb_ub),
    }


print("  gate k(tau0) = %.3e" % k_arch(np.array([TAU0]))[0], flush=True)
checks["GATE |k(tau0)| < 1e-6"] = bool(abs(k_arch(np.array([TAU0]))[0]) < 1e-6)

rows = {}
for L in GRID:
    r = run_level(L)
    rows["%.2f" % L] = r
    print("  L=%-5.2f x=%-9.1f teeth=%-5d W=%+.6e  pole=%.4e near=%+.4e "
          "far=%+.4e comb=%.4e  crude=%+.4e" %
          (L, r["x"], r["teeth"], r["W"], r["pole_term"], r["near"],
           r["far"], r["comb"], r["crude_ledger"]), flush=True)
data["rows"] = rows

checks["P-161a W > 0 at every grid point"] = \
    bool(all(rows[k]["W"] > 0 for k in rows))
checks["P-161b hand bounds hold at every grid point"] = \
    bool(all(rows[k]["pole_lb_holds"] and rows[k]["near_ub_holds"]
             and rows[k]["comb_ub_holds"] for k in rows))
checks["IDENTITY norm2 <= M0 at every grid point"] = \
    bool(all(rows[k]["norm2_le_M0"] for k in rows))
checks["IDENTITY M0 = int cosh^2 beta (evenness) rel dev < 1e-6"] = \
    bool(all(rows[k]["M0_even_identity_dev"] < 1e-6 for k in rows))

data["runtime_seconds"] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for kk, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", kk))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data["runtime_seconds"]))
with open(os.path.join(OUTDIR, "161_payment_pencil_bench.json"), "w") as f:
    json.dump({"checks": checks, "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/161_payment_pencil_bench.json")
