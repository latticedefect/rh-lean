# compute/sage/leeyang_tied_scale/leeyang_tied_scale.py — the inverse Lee–Yang problem at scales tied to the zeta zeros.
# Proposal: compute/receipts/2026-11-10_leeyang_tied_scale/proposal.md (commit df10a293), registered before this file was run.
# Usage (repository root): sage -python compute/sage/leeyang_tied_scale/leeyang_tied_scale.py [MMAX]
#
# ---- PROPOSAL (copied from proposal.md) ----
QUESTION = ("For M = 1..7 and sigma tied to the zeros (sigma*gamma_M <= pi < sigma*gamma_{M+1}), is prod_j (z^2 - 2cos(sigma*gamma_j)z + 1) "
            "the diagonal partition function of a ferromagnet on 2M sites, and does the periodic approximant approach Xi/Xi(0) on |t| <= 10?")
HYPOTHESIS = "Every M <= 7 has a registered sigma that passes the necessary conditions and is solved (r <= 1e-8); E(7) < E(3); solver control passes."
REFUTES = "R1: some M <= 7 fails at every registered sigma (a necessary condition, or no start reaches r <= 1e-4). R2: E(7) >= E(3)."
NODES = ["RH_ConnectRuelle_rh_of_leeYang_ising_diagonal", "RH_ConnectRuelle_rh_of_xiIsLeeYangLimit"]
# ---------------------------------------------
import os, sys, time, json, subprocess, platform
from math import comb
import numpy as np
from scipy.optimize import least_squares
import mpmath as mp

mp.mp.dps = 30
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 7
OUT = os.path.join("compute", "receipts", "2026-11-10_leeyang_tied_scale")
os.makedirs(os.path.join(OUT, "data"), exist_ok=True)


class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()


_log = open(os.path.join(OUT, "log.txt"), "w")
sys.stdout = _Tee(sys.__stdout__, _log); sys.stderr = _Tee(sys.__stderr__, _log)
t0 = time.time()
FRACS = [0.25, 0.5, 0.75]
NSTART = 12
params = {"MMAX": MMAX, "fracs": FRACS, "starts": NSTART, "dps": 30, "solved": 1e-8, "fail": 1e-4,
          "grid": "rho 0..10 step 0.5, 24 angles", "seed": "20261110 + 100 M + round(4 f)", "control_seed": 7}

GAMMA = [float(mp.zetazero(k).imag) for k in range(1, MMAX + 2)]
print("gamma:", GAMMA)


def xi_line(t):
    s = mp.mpf(1) / 2 + 1j * t
    return s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


XI0 = xi_line(0)
GRID = [r * np.exp(2j * np.pi * k / 24) for r in np.arange(0, 10.0001, 0.5) for k in range(24)]
XIG = np.array([complex(xi_line(mp.mpc(t.real, t.imag)) / XI0) for t in GRID])
XIMAX = np.max(np.abs(XIG))


def subsets(N):
    return ((np.arange(2 ** N)[:, None] >> np.arange(N)) & 1).astype(float)


def coeffs_from_J(Jvec, N, X, sizes, iu):
    J = np.zeros((N, N)); J[iu] = Jvec; J = J + J.T
    cut = np.einsum("si,ij,sj->s", X, J, 1 - X)
    w = np.exp(-2.0 * cut)
    return np.bincount(sizes, weights=w, minlength=N + 1)


def solve(target, N, seed):
    X = subsets(N); sizes = X.sum(1).astype(int); iu = np.triu_indices(N, 1)
    lt = np.log(target[1:N])
    rng = np.random.default_rng(seed); best = None
    for _ in range(NSTART):
        x0 = rng.uniform(0, 1, len(iu[0]))
        f = lambda x: np.log(coeffs_from_J(x, N, X, sizes, iu)[1:N]) - lt
        r = least_squares(f, x0, bounds=(0, np.inf), method="trf", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
        res = float(np.max(np.abs(r.fun)))
        if best is None or res < best[0]:
            best = (res, r.x.copy())
    a = coeffs_from_J(best[1], N, X, sizes, iu)
    return best[0], best[1], a


def W_zeros(sig, gam, t):
    out = 1.0 + 0j
    for g in gam:
        out *= 1 - np.sin(sig * t / 2) ** 2 / np.sin(sig * g / 2) ** 2
    return out


def W_ising(a, sig, M, t):
    z = np.exp(1j * sig * t)
    return np.exp(-1j * sig * M * t) * np.polyval(a[::-1], z) / np.sum(a)


results = {}; rows = []
# solver control: a random ferromagnet on 10 sites, its own coefficients as the target
N0 = 10; X0 = subsets(N0); sz0 = X0.sum(1).astype(int); iu0 = np.triu_indices(N0, 1)
J0 = np.random.default_rng(7).uniform(0, 1, len(iu0[0]))
a0 = coeffs_from_J(J0, N0, X0, sz0, iu0)
rc, _, _ = solve(a0, N0, 7)
control_ok = rc <= 1e-8
results["solver control residual (10 sites)"] = f"{rc:.2e}"
print(f"solver control: residual {rc:.2e} -> {'PASS' if control_ok else 'FAIL'}", flush=True)

for M in range(1, MMAX + 1):
    N = 2 * M
    for f in FRACS:
        sig = np.pi / (GAMMA[M - 1] + f * (GAMMA[M] - GAMMA[M - 1]))
        gam = GAMMA[:M]
        P = np.array([1.0])
        for g in gam:
            P = np.convolve(P, np.array([1.0, -2 * np.cos(sig * g), 1.0]))
        a = P[::-1]   # a_k, k = 0..N (palindromic)
        a = a / a[0]
        ratio = max(a[k] / comb(N, k) for k in range(N + 1))
        nec = bool(np.all(a > 0) and ratio <= 1 + 1e-12)
        EW = float(np.max(np.abs(np.array([W_zeros(sig, gam, t) for t in GRID]) - XIG)) / XIMAX)
        row = {"M": M, "f": f, "sigma": sig, "min_a": float(a.min()), "max_a_over_binom": float(ratio), "necessary": nec, "E_zeros": EW}
        if nec:
            res, Jbest, ah = solve(a, N, 20261110 + 100 * M + round(4 * f))
            ang = np.sort(np.abs(np.angle(np.roots(ah[::-1]))))[::2] if N > 0 else []
            tgt = np.sort(sig * np.array(gam))
            angerr = float(np.max(np.abs(np.sort(ang)[:M] - tgt))) if len(ang) >= M else float("nan")
            pos = Jbest[Jbest > 1e-14]
            EJ = float(np.max(np.abs(np.array([W_ising(ah, sig, M, t) for t in GRID]) - XIG)) / XIMAX)
            row.update({"residual": res, "solved": res <= 1e-8, "failed": res > 1e-4, "angle_err": angerr,
                        "J_min_pos": float(pos.min()) if len(pos) else 0.0, "J_zero": int(np.sum(Jbest <= 1e-14)),
                        "J_max": float(Jbest.max()), "E_J": EJ})
        rows.append(row)
        print(json.dumps(row), flush=True)

with open(os.path.join(OUT, "data", "rows.json"), "w") as fh:
    json.dump({"gamma": GAMMA, "rows": rows, "solver_control_residual": rc}, fh, indent=1)

perM = {}
for M in range(1, MMAX + 1):
    rs = [r for r in rows if r["M"] == M]
    perM[M] = {"solved": any(r.get("solved") for r in rs), "allfail": all((not r["necessary"]) or r.get("failed") for r in rs),
               "bestE": min(r["E_zeros"] for r in rs)}
H1 = all(perM[M]["solved"] for M in perM)
H2 = MMAX >= 7 and perM[7]["bestE"] < perM[3]["bestE"]
R1 = any(perM[M]["allfail"] for M in perM)
VERDICT = ("positive" if (H1 and H2 and control_ok) else "negative" if (R1 and control_ok) else "inconclusive")
for M in perM:
    results[f"M = {M}: solved at some sigma / all fail / best E_zeros"] = f"{perM[M]['solved']} / {perM[M]['allfail']} / {perM[M]['bestE']:.3e}"
results["H1 (all M solved)"] = H1; results["H2 (E(7) < E(3))"] = H2; results["R1"] = R1

commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as fh:
    fh.write(f"# leeyang_tied_scale — run\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
             f"- NODES: {', '.join(NODES)}\n- registered: proposal.md, commit df10a293\n\n## Run\n"
             f"- command: `sage -python compute/sage/leeyang_tied_scale/leeyang_tied_scale.py {MMAX}`\n"
             f"- python {platform.python_version()}, numpy {np.__version__}, mpmath {mp.__version__}\n- machine: {platform.platform()}\n"
             f"- repo commit: {commit}\n- parameters: `{json.dumps(params)}`\n- wall time: {time.time() - t0:.1f} s\n- log: log.txt; data: data/rows.json\n")
with open(os.path.join(OUT, "RESULTS.md"), "w") as fh:
    fh.write(f"# leeyang_tied_scale — results (2026-11-10)\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
    for k, v in results.items():
        fh.write(f"| {k} | {v} |\n")
    fh.write("\n| M | f | sigma | min a_k | max a_k/C(2M,k) | necessary | residual | angle err | J_min>0 | #J=0 | J_max | E_zeros | E_J |\n|"
             + "---|" * 13 + "\n")
    for r in rows:
        g = lambda k, fmt="{:.2e}": (fmt.format(r[k]) if k in r and isinstance(r[k], float) else str(r.get(k, "-")))
        fh.write(f"| {r['M']} | {r['f']} | {r['sigma']:.4f} | {g('min_a')} | {g('max_a_over_binom','{:.3f}')} | {r['necessary']} | "
                 f"{g('residual')} | {g('angle_err')} | {g('J_min_pos')} | {r.get('J_zero','-')} | {g('J_max','{:.3f}')} | {g('E_zeros')} | {g('E_J')} |\n")
print(f"receipt written to {OUT} (verdict: {VERDICT})")
