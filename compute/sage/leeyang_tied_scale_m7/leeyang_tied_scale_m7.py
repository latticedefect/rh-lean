# compute/sage/leeyang_tied_scale_m7/leeyang_tied_scale_m7.py — the inverse Lee–Yang problem at scales tied to the zeta zeros,
# rerun to completion. Proposal: compute/receipts/2026-11-12_leeyang_tied_scale_m7/proposal.md (commit 08b847c5), which keeps the
# registered design of compute/receipts/2026-11-10_leeyang_tied_scale/proposal.md (commit df10a293).
# A copy of compute/sage/leeyang_tied_scale/leeyang_tied_scale.py with these changes and no others (proposal, "What changes"):
#   (1) OUT is this run's receipt folder ($LYT_OUT overrides it, for a smoke test only); (2) least_squares gets the exact Jacobian (`jac_log`; coeffs_from_J unchanged);
#   (3) the 12 starts of a scale run in parallel (<= 4 processes), drawn in the same order from the same generator, best chosen as
#   before; (4) rows written as they complete (rows{TAG}.jsonl), M from MMIN to MMAX; (5) a wall-clock budget. The body is under a
#   main guard (the worker processes import the functions); controls C-J and C-R added.
# Usage (repository root): sage -python compute/sage/leeyang_tied_scale_m7/leeyang_tied_scale_m7.py MMIN MMAX BUDGET_S TAG
#   run A: 1 7 0 ""     (BUDGET_S = 0: no budget; writes RUN.md, RESULTS.md, data/rows.json)
#   run B: 8 8 3600 _m8 (writes data/rows_m8.json, data/m8_table.md, log_m8.txt)
#
# ---- PROPOSAL (copied from the old script; unchanged) ----
QUESTION = ("For M = 1..7 and sigma tied to the zeros (sigma*gamma_M <= pi < sigma*gamma_{M+1}), is prod_j (z^2 - 2cos(sigma*gamma_j)z + 1) "
            "the diagonal partition function of a ferromagnet on 2M sites, and does the periodic approximant approach Xi/Xi(0) on |t| <= 10?")
HYPOTHESIS = "Every M <= 7 has a registered sigma that passes the necessary conditions and is solved (r <= 1e-8); E(7) < E(3); solver control passes."
REFUTES = "R1: some M <= 7 fails at every registered sigma (a necessary condition, or no start reaches r <= 1e-4). R2: E(7) >= E(3)."
NODES = ["RH_ConnectRuelle_rh_of_leeYang_ising_diagonal", "RH_ConnectRuelle_rh_of_xiIsLeeYangLimit"]
# ---------------------------------------------
import os, sys, time, json, subprocess, platform
from math import comb
from multiprocessing import get_context
import numpy as np
from scipy.optimize import least_squares
import mpmath as mp

mp.mp.dps = 30
OUT = os.environ.get("LYT_OUT") or os.path.join("compute", "receipts", "2026-11-12_leeyang_tied_scale_m7")   # LYT_OUT: smoke tests only
OLD = os.path.join("compute", "receipts", "2026-11-10_leeyang_tied_scale", "data", "rows.json")
FRACS = [0.25, 0.5, 0.75]
NSTART = 12
NPROC = 4


class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()


def xi_line(t):
    s = mp.mpf(1) / 2 + 1j * t
    return s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def subsets(N):
    return ((np.arange(2 ** N)[:, None] >> np.arange(N)) & 1).astype(float)


def coeffs_from_J(Jvec, N, X, sizes, iu):
    J = np.zeros((N, N)); J[iu] = Jvec; J = J + J.T
    cut = np.einsum("si,ij,sj->s", X, J, 1 - X)
    w = np.exp(-2.0 * cut)
    return np.bincount(sizes, weights=w, minlength=N + 1)


_SET = {}
def _setup(N):
    if N not in _SET:
        X = subsets(N); sizes = X.sum(1).astype(int); iu = np.triu_indices(N, 1)
        Sep = (X[:, iu[0]] != X[:, iu[1]]).astype(float)          # S separates i, j: d cut(S) / d J_ij = 1
        H = np.zeros((2 ** N, N + 1)); H[np.arange(2 ** N), sizes] = 1.0
        _SET.clear(); _SET[N] = (X, sizes, iu, Sep, H)
    return _SET[N]


def jac_a(Jvec, N):
    """the exact Jacobian d a_k / d J_ij = -2 sum_{|S| = k, S separates i, j} exp(-2 cut(S)), with a = coeffs_from_J."""
    X, sizes, iu, Sep, H = _setup(N)
    J = np.zeros((N, N)); J[iu] = Jvec; J = J + J.T
    cut = np.einsum("si,ij,sj->s", X, J, 1 - X)
    w = np.exp(-2.0 * cut)
    return np.bincount(sizes, weights=w, minlength=N + 1), -2.0 * (H.T @ (w[:, None] * Sep))


def _start(task):
    """one start of the old `solve` loop, with the exact Jacobian of the residual."""
    target, N, x0 = task
    X, sizes, iu, Sep, H = _setup(N)
    lt = np.log(target[1:N])
    f = lambda x: np.log(coeffs_from_J(x, N, X, sizes, iu)[1:N]) - lt
    def jac_log(x):
        a, Ja = jac_a(x, N)
        return Ja[1:N] / a[1:N, None]
    t0 = time.time()
    r = least_squares(f, x0, jac=jac_log, bounds=(0, np.inf), method="trf", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
    return float(np.max(np.abs(r.fun))), r.x.copy(), int(r.nfev), int(r.status), round(time.time() - t0, 1)


def solve(target, N, seed, pool, deadline=None):
    iu = np.triu_indices(N, 1)
    rng = np.random.default_rng(seed); best = None
    x0s = [rng.uniform(0, 1, len(iu[0])) for _ in range(NSTART)]       # the old loop's draws, in order
    jobs = [pool.apply_async(_start, ((target, N, x0),)) for x0 in x0s]
    outs = []
    for j in jobs:
        tmo = None if deadline is None else max(1.0, deadline - time.time())
        outs.append(j.get(timeout=tmo))                                 # raises multiprocessing.TimeoutError past the budget
    stats = []
    for res, x, nfev, status, wall in outs:                            # in start order, as the old loop
        stats.append({"residual": res, "nfev": nfev, "status": status, "wall_s": wall})
        if best is None or res < best[0]:
            best = (res, x.copy())
    X = subsets(N); sizes = X.sum(1).astype(int)
    a = coeffs_from_J(best[1], N, X, sizes, iu)
    return best[0], best[1], a, stats


def W_zeros(sig, gam, t):
    out = 1.0 + 0j
    for g in gam:
        out *= 1 - np.sin(sig * t / 2) ** 2 / np.sin(sig * g / 2) ** 2
    return out


def W_ising(a, sig, M, t):
    z = np.exp(1j * sig * t)
    return np.exp(-1j * sig * M * t) * np.polyval(a[::-1], z) / np.sum(a)


if __name__ == "__main__":
    import multiprocessing as mpr
    MMIN, MMAX = int(sys.argv[1]), int(sys.argv[2])
    BUDGET = float(sys.argv[3]); TAG = sys.argv[4] if len(sys.argv) > 4 else ""
    os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
    _log = open(os.path.join(OUT, f"log{TAG}.txt"), "w")
    sys.stdout = _Tee(sys.__stdout__, _log); sys.stderr = _Tee(sys.__stderr__, _log)
    t0 = time.time()
    deadline = (t0 + BUDGET) if BUDGET > 0 else None
    params = {"MMIN": MMIN, "MMAX": MMAX, "budget_s": BUDGET, "fracs": FRACS, "starts": NSTART, "dps": 30, "solved": 1e-8,
              "fail": 1e-4, "grid": "rho 0..10 step 0.5, 24 angles", "seed": "20261110 + 100 M + round(4 f)", "control_seed": 7,
              "jacobian": "exact", "processes": NPROC}

    GAMMA = [float(mp.zetazero(k).imag) for k in range(1, MMAX + 2)]
    print("gamma:", GAMMA)
    XI0 = xi_line(0)
    GRID = [r * np.exp(2j * np.pi * k / 24) for r in np.arange(0, 10.0001, 0.5) for k in range(24)]
    XIG = np.array([complex(xi_line(mp.mpc(t.real, t.imag)) / XI0) for t in GRID])
    XIMAX = np.max(np.abs(XIG))

    pool = get_context('spawn').Pool(NPROC)
    results = {}; rows = []; ctl = {}
    # solver control (old): a random ferromagnet on 10 sites, its own coefficients as the target
    N0 = 10; X0 = subsets(N0); sz0 = X0.sum(1).astype(int); iu0 = np.triu_indices(N0, 1)
    J0 = np.random.default_rng(7).uniform(0, 1, len(iu0[0]))
    a0 = coeffs_from_J(J0, N0, X0, sz0, iu0)
    rc, _, _, _ = solve(a0, N0, 7, pool)
    control_ok = rc <= 1e-8
    results["solver control residual (10 sites)"] = f"{rc:.2e}"
    print(f"solver control: residual {rc:.2e} -> {'PASS' if control_ok else 'FAIL'}", flush=True)
    # C-J: the exact Jacobian against central differences at J0
    _, Ja = jac_a(J0, N0); h = 1e-6; Jfd = np.zeros_like(Ja)
    for p in range(len(J0)):
        e = np.zeros_like(J0); e[p] = h
        Jfd[:, p] = (coeffs_from_J(J0 + e, N0, X0, sz0, iu0) - coeffs_from_J(J0 - e, N0, X0, sz0, iu0)) / (2 * h)
    ctl["C-J"] = float(np.max(np.abs(Ja - Jfd)) / np.max(np.abs(Ja)))
    print(f"C-J: exact Jacobian against central differences, relative {ctl['C-J']:.2e}", flush=True)

    rows_f = open(os.path.join(OUT, "data", f"rows{TAG}.jsonl"), "w")
    stopped = False
    for M in range(MMIN, MMAX + 1):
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
            if nec and not stopped:
                ts = time.time()
                try:
                    res, Jbest, ah, stats = solve(a, N, 20261110 + 100 * M + round(4 * f), pool, deadline)
                except mpr.TimeoutError:
                    stopped = True
                    pool.terminate(); pool = None
                    row.update({"unfinished": True, "budget_s": BUDGET})
                    print(f"M = {M}, f = {f}: budget of {BUDGET:.0f} s reached after {time.time() - ts:.0f} s on this scale; stopped",
                          flush=True)
                if not row.get("unfinished"):
                    ang = np.sort(np.abs(np.angle(np.roots(ah[::-1]))))[::2] if N > 0 else []
                    tgt = np.sort(sig * np.array(gam))
                    angerr = float(np.max(np.abs(np.sort(ang)[:M] - tgt))) if len(ang) >= M else float("nan")
                    pos = Jbest[Jbest > 1e-14]
                    EJ = float(np.max(np.abs(np.array([W_ising(ah, sig, M, t) for t in GRID]) - XIG)) / XIMAX)
                    row.update({"residual": res, "solved": res <= 1e-8, "failed": res > 1e-4, "angle_err": angerr,
                                "J_min_pos": float(pos.min()) if len(pos) else 0.0, "J_zero": int(np.sum(Jbest <= 1e-14)),
                                "J_max": float(Jbest.max()), "E_J": EJ, "starts": stats, "scale_wall_s": round(time.time() - ts, 1),
                                "J": [float(t) for t in Jbest]})
            elif nec and stopped:
                row.update({"unfinished": True, "budget_s": BUDGET})
            rows.append(row)
            rows_f.write(json.dumps(row) + "\n"); rows_f.flush()
            print(json.dumps({k: v for k, v in row.items() if k not in ("starts", "J")}), flush=True)
    if pool is not None:
        pool.close(); pool.join()

    with open(os.path.join(OUT, "data", f"rows{TAG}.json"), "w") as fh:
        json.dump({"gamma": GAMMA, "rows": rows, "solver_control_residual": rc, "controls": ctl}, fh, indent=1)

    g = lambda r, k, fmt="{:.2e}": (fmt.format(r[k]) if k in r and isinstance(r[k], float) else str(r.get(k, "-")))
    table = ["| M | f | sigma | min a_k | max a_k/C(2M,k) | necessary | residual | angle err | J_min>0 | #J=0 | J_max | E_zeros | E_J | best start nfev | scale wall (s) |",
             "|" + "---|" * 15]
    for r in rows:
        if r.get("unfinished"):
            table.append(f"| {r['M']} | {r['f']} | {r['sigma']:.4f} | {g(r, 'min_a')} | {g(r, 'max_a_over_binom', '{:.3f}')} | "
                         f"{r['necessary']} | unfinished (budget {r['budget_s']:.0f} s) | - | - | - | - | {g(r, 'E_zeros')} | - | - | - |")
            continue
        bn = min(r["starts"], key=lambda s: s["residual"])["nfev"] if "starts" in r else "-"
        table.append(f"| {r['M']} | {r['f']} | {r['sigma']:.4f} | {g(r, 'min_a')} | {g(r, 'max_a_over_binom', '{:.3f}')} | {r['necessary']} | "
                     f"{g(r, 'residual')} | {g(r, 'angle_err')} | {g(r, 'J_min_pos')} | {r.get('J_zero', '-')} | {g(r, 'J_max', '{:.3f}')} | "
                     f"{g(r, 'E_zeros')} | {g(r, 'E_J')} | {bn} | {r.get('scale_wall_s', '-')} |")
    if TAG:
        open(os.path.join(OUT, "data", f"{TAG.strip('_')}_table.md"), "w").write("\n".join(table) + "\n")
        print(f"run {TAG}: {len(rows)} rows, wall {time.time() - t0:.1f} s", flush=True)
        sys.exit(0)

    # C-R: reproduction of the old rows (M <= 6)
    old = json.load(open(OLD))["rows"]
    cr, crs = 0.0, []
    for o in old:
        n = next((r for r in rows if r["M"] == o["M"] and r["f"] == o["f"]), None)
        if n is None: crs.append(f"missing {o['M']} {o['f']}"); continue
        for k in ("sigma", "E_zeros", "min_a", "max_a_over_binom"):
            cr = max(cr, abs(n[k] - o[k]) / max(abs(o[k]), 1e-300))
        if n["necessary"] != o["necessary"]: crs.append(f"necessary {o['M']} {o['f']}")
        if o.get("solved") and not n.get("solved"): crs.append(f"not solved again {o['M']} {o['f']}")
    ctl["C-R_rel"] = cr; ctl["C-R_issues"] = crs
    cfail = [s for s in ([f"C-J {ctl['C-J']:.1e}"] if ctl["C-J"] > 1e-5 else []) +
             ([f"C-R {cr:.1e}"] if cr > 1e-12 else []) + crs]

    perM = {}
    for M in range(MMIN, MMAX + 1):
        rs = [r for r in rows if r["M"] == M]
        perM[M] = {"solved": any(r.get("solved") for r in rs), "allfail": all((not r["necessary"]) or r.get("failed") for r in rs),
                   "bestE": min(r["E_zeros"] for r in rs)}
    H1 = all(perM[M]["solved"] for M in perM) and MMIN == 1
    H2 = MMAX >= 7 and perM[7]["bestE"] < perM[3]["bestE"]
    R1 = any(perM[M]["allfail"] for M in perM)
    VERDICT = ("inconclusive" if cfail else
               "positive" if (H1 and H2 and control_ok) else "negative" if (R1 and control_ok) else "inconclusive")
    for M in perM:
        results[f"M = {M}: solved at some sigma / all fail / best E_zeros"] = f"{perM[M]['solved']} / {perM[M]['allfail']} / {perM[M]['bestE']:.3e}"
    results["H1 (all M solved)"] = H1; results["H2 (E(7) < E(3))"] = H2; results["R1"] = R1
    results["C-J (exact Jacobian vs central differences)"] = f"{ctl['C-J']:.2e}"
    results["C-R (old rows M <= 6 reproduced, max relative difference)"] = f"{cr:.2e}" + (f"; issues {crs}" if crs else "")

    commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    with open(os.path.join(OUT, "RUN.md"), "w") as fh:
        fh.write(f"# leeyang_tied_scale_m7 — run\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
                 f"- NODES: {', '.join(NODES)}\n- registered: proposal.md, commit 08b847c5 (the design of df10a293)\n\n## Run A\n"
                 f"- command: `sage -python compute/sage/leeyang_tied_scale_m7/leeyang_tied_scale_m7.py {MMIN} {MMAX} {BUDGET:.0f} \"{TAG}\"`\n"
                 f"- python {platform.python_version()}, numpy {np.__version__}, mpmath {mp.__version__}\n- machine: {platform.platform()}\n"
                 f"- repo commit: {commit}\n- parameters: `{json.dumps(params)}`\n- wall time: {time.time() - t0:.1f} s\n- log: log.txt; data: data/rows.json, data/rows.jsonl\n")
    with open(os.path.join(OUT, "RESULTS.md"), "w") as fh:
        fh.write(f"# leeyang_tied_scale_m7 — results (2026-11-12)\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
        for k, v in results.items():
            fh.write(f"| {k} | {v} |\n")
        fh.write("\n" + "\n".join(table) + "\n")
    print(f"receipt written to {OUT} (verdict: {VERDICT})")
