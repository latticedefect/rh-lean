"""350: octant three-color close limits on the golden Brandt tower, 2026-09-13.

Level P, window f(w) = bump(w/r) cos(k w).  G(m,n) = tr(T_m T_n) on {1} and the prime powers below P.
Tooth coefficient c_n = sqrt(w_n / G(n,n)),
  w_n = Lambda(n) [ J(log n)/sqrt(n) + J(log(P/n)) / (sqrt(nP) (1 - (n/P)^2)) ],
  J(u) = int Phi(w) Phi(w+u) (f(w) - f(w+u))^2 dw.
Amplitudes a_pm(u) = exp(pm u/4) / sqrt(2 cosh(u/2)), u = log(P/n).
O = orientation energy, C = coherent trace square, s = photon moment, C_ward = C after the n = 1 Ward centring.
Targets: E = arch + prime energy, Var_nu(f) with nu = 4 cosh(w/2) Phi(w) dw.
"""

from sage.all import *
from pathlib import Path
import importlib.util
import json
import time
import numpy as np

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
rh_root = source.parent.parent
probe_path = rh_root / "lean_rh_final" / "RHClose" / "verification" / "September06PolyaComparisonProbe.py"
spec = importlib.util.spec_from_file_location("polya_probe", probe_path)
probe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probe)

OUT = source.parent / "_out"
OUT.mkdir(exist_ok=True)
ROWS = OUT / "350_octant_limits_golden_tower.jsonl"
ROWS.write_text("")

LEVELS = [23r, 67r, 107r, 167r, 313r, 383r]
WINDOWS = [(0.35r, 0.0r), (0.7r, 0.0r), (1.4r, 0.0r), (1.4r, 12.0r)]
U_MAX = 6.0r
T_GRID = np.linspace(-4.0r, 4.0r, 4001r)
U_GRID = np.linspace(0.0r, U_MAX, 4801r)
W_GRID = np.linspace(-4.0r, 4.0r, 8001r)
trapezoid = getattr(np, "trapezoid", None) or np.trapz


def append(row):
    with ROWS.open("a") as handle:
        handle.write(json.dumps(row) + "\n")
        handle.flush()


@parallel(ncpus=6)
def level_gram(P):
    start = time.time()
    module = BrandtModule(P)
    H = int(module.dimension())
    support = [1r] + [int(n) for n in range(2r, P) if ZZ(n).is_prime_power()]
    ones = vector(QQ, [1r] * H)
    mats = {1r: identity_matrix(QQ, H)}
    for n in support[1r:]:
        Tn = matrix(QQ, module.hecke_matrix(n))
        assert Tn * ones == sigma(n, 1r) * ones
        mats[n] = Tn
    size = len(support)
    gram = []
    for i in range(size):
        line = []
        for j in range(size):
            value = (mats[support[i]] * mats[support[j]]).trace()
            assert value in ZZ
            line.append(int(value))
        gram.append(line)
    return {"P": int(P), "H": H, "support": support, "gram": gram, "seconds": float(time.time() - start)}


def window_values(points, radius, freq):
    return probe.cinf_bump(points / radius) * np.cos(freq * points)


def jump_grid(radius, freq):
    out = np.empty(len(U_GRID))
    quad = np.full(len(T_GRID), T_GRID[1r] - T_GRID[0r])
    quad[[0r, -1r]] *= 0.5r
    for start in range(0r, len(U_GRID), 200r):
        u = U_GRID[start:start + 200r, None]
        left = T_GRID[None, :] - u / 2.0r
        right = T_GRID[None, :] + u / 2.0r
        phl, _ = probe.phi_and_second(left)
        phr, _ = probe.phi_and_second(right)
        diff = window_values(right, radius, freq) - window_values(left, radius, freq)
        out[start:start + 200r] = (phl * phr * diff * diff) @ quad
    return out


def targets(radius, freq, J):
    K = np.zeros_like(U_GRID)
    K[1r:] = np.exp(-U_GRID[1r:] / 2.0r) / (-np.expm1(-2.0r * U_GRID[1r:]))
    arch = float(trapezoid(K * J, U_GRID))
    end = int(np.exp(U_MAX)) + 1r
    vm = probe.mangoldt(end)
    prime_full = 0.0r
    for n in range(2r, end + 1r):
        if vm[n] > 0:
            prime_full += vm[n] / np.sqrt(n) * np.interp(np.log(n), U_GRID, J)
    phi_w, _ = probe.phi_and_second(W_GRID)
    qw = np.full(len(W_GRID), W_GRID[1r] - W_GRID[0r])
    qw[[0r, -1r]] *= 0.5r
    dens = 4.0r * np.cosh(W_GRID / 2.0r) * phi_w * qw
    mass = float(dens.sum())
    f = window_values(W_GRID, radius, freq)
    mean = float((dens * f).sum() / mass)
    var = float((dens * (f - mean) ** 2r).sum() / mass)
    return arch, float(prime_full), var, mass


def amplitudes(u):
    scale = np.sqrt(2.0r * np.cosh(u / 2.0r))
    return np.exp(u / 4.0r) / scale, np.exp(-u / 4.0r) / scale


t0 = time.time()
window_data = []
for radius, freq in WINDOWS:
    J = jump_grid(radius, freq)
    arch, prime_full, var, mass = targets(radius, freq, J)
    window_data.append((radius, freq, J, arch, prime_full, var, mass))
    print("window r=%s k=%s arch=%r prime_full=%r var=%r mass=%r t=%.1fs"
          % (radius, freq, arch, prime_full, var, mass, time.time() - t0), flush=True)

summary = []
for (args, kwargs), rec in sorted(level_gram(LEVELS), key=lambda item: item[0][0][0]):
    P = rec["P"]
    support = np.array(rec["support"], dtype=float)
    G = np.array(rec["gram"], dtype=float)
    vm = probe.mangoldt(P)
    lam = np.array([vm[int(n)] for n in rec["support"]])
    u = np.log(P / support)
    sig = np.array([float(sigma(int(n), 1r)) for n in rec["support"]])
    ap, am = amplitudes(u)
    print("level P=%d H=%d teeth=%d gram %.1fs" % (P, rec["H"], len(support), rec["seconds"]), flush=True)
    for radius, freq, J, arch, prime_full, var, mass in window_data:
        prime_w = lam / np.sqrt(support) * np.interp(np.log(support), U_GRID, J)
        horizon_w = np.zeros_like(support)
        keep = (u <= U_MAX) & (lam > 0r)
        horizon_w[keep] = (lam[keep] / (np.sqrt(support[keep] * P) * (-np.expm1(-2.0r * u[keep])))
                           * np.interp(u[keep], U_GRID, J))
        weights = prime_w + horizon_w
        c = np.sqrt(weights / np.diag(G))
        fp = ap * c
        fm = am * c
        beta = fp + fm
        O = float(fp @ G @ fp + fm @ G @ fm)
        C = float(beta @ G @ beta)
        s = float(beta @ sig)
        beta_w = beta.copy()
        beta_w[0r] -= s
        C_ward = float(beta_w @ G @ beta_w)
        E_full = arch + prime_full
        row = {
            "P": P, "H": rec["H"], "teeth": int(len(support)), "radius": radius, "freq": freq,
            "E_diag": float(weights.sum()), "prime_to_P": float(prime_w.sum()), "horizon_sum": float(horizon_w.sum()),
            "arch": arch, "prime_full": prime_full, "E_full": E_full, "var": var, "nu_mass": mass,
            "O": O, "C": C, "photon_moment": s, "C_cusp": C - s * s, "C_ward": C_ward,
            "O_over_E": O / E_full, "Ediag_over_E": float(weights.sum()) / E_full,
            "fourC_over_var": 4.0r * C / var, "fourC_cusp_over_var": 4.0r * (C - s * s) / var,
            "fourC_ward_over_var": 4.0r * C_ward / var, "O_over_halfC": O / (C / 2.0r),
            "E_over_var_eighth": E_full / (var / 8.0r),
        }
        append(row)
        summary.append(row)
        print("P=%3d r=%.2f k=%4.1f O/E=%.6f Ediag/E=%.6f 4C/V=%.6g 4Ccusp/V=%.6g 4Cward/V=%.6g O/(C/2)=%.6f E/(V/8)=%.6f"
              % (P, radius, freq, row["O_over_E"], row["Ediag_over_E"], row["fourC_over_var"],
                 row["fourC_cusp_over_var"], row["fourC_ward_over_var"], row["O_over_halfC"],
                 row["E_over_var_eighth"]), flush=True)

(OUT / "350_octant_limits_golden_tower.json").write_text(json.dumps({
    "levels": LEVELS, "windows": [[r, k] for r, k in WINDOWS], "u_max": U_MAX,
    "grids": {"t": len(T_GRID), "u": len(U_GRID), "w": len(W_GRID)},
    "probe": str(probe_path.relative_to(rh_root)), "rows": summary,
    "elapsed_s": time.time() - t0,
}, indent=2) + "\n")
print("done %.1fs" % (time.time() - t0), flush=True)
