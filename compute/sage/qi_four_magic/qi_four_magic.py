# compute/sage/qi_four_magic/qi_four_magic.py — a dual certificate (MagicK) for the Q(i) form at level 4.
# Proposal: compute/receipts/2026-11-11_qi_four_magic/proposal.md (commit 2c79f3b7), registered before this file was run.
# Usage (repository root): sage -python compute/sage/qi_four_magic/qi_four_magic.py
#
# ---- PROPOSAL (copied from proposal.md) ----
QUESTION = ("Is there a certificate K(tau) + sum_j d_j cos(tau s_j) + c Pi(tau) >= m > 0 on tau >= 0 (s_j > log 4), with few "
            "frequencies and small coefficients?")
HYPOTHESIS = "Some J <= 40 gives a certificate with fine-grid minimum >= 0.05 and the tail bound holding for tau >= 60."
REFUTES = "The LP optimum m is < 0 at J = 80."
NODES = []
# ---------------------------------------------
import os, sys, time, json, subprocess, platform
import numpy as np
import mpmath as mp
from scipy.optimize import linprog

mp.mp.dps = 30
OUT = os.path.join("compute", "receipts", "2026-11-11_qi_four_magic")
os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
logf = open(os.path.join(OUT, "log.txt"), "w")


def log(*a):
    s = " ".join(str(x) for x in a)
    print(s); logf.write(s + "\n"); logf.flush()


L = mp.log(4)
LOG2 = mp.log(2)
SQ2 = mp.sqrt(2)


def k(t):
    return mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi)


def kchi(t):
    return mp.re(mp.digamma(mp.mpf(3) / 4 + 1j * mp.mpf(t) / 2)) + mp.log(4) - mp.log(mp.pi)


def K(t):
    t = mp.mpf(t)
    return k(t) + kchi(t) - SQ2 * LOG2 * mp.cos(t * LOG2)


def Pi(t):
    t = mp.mpf(t)
    return 2 * (mp.sinh(L / 2) / 2 * mp.cos(t * L) + t * mp.cosh(L / 2) * mp.sin(t * L)) / (t ** 2 + mp.mpf(1) / 4)


t0 = time.time()
# ---- controls ----
ctl = {}
ctl["Pi_quad"] = max(abs(Pi(t) - mp.quad(lambda u: mp.cosh(u / 2) * mp.cos(mp.mpf(t) * u), [-L, L]))
                     for t in [0, 0.7, 2.3, 5, 17])
ctl["k0_closed"] = abs(k(0) - (-mp.euler - mp.pi / 2 - 3 * mp.log(2) - mp.log(mp.pi)))
ctl["kernel_identity"] = max(abs(kchi(t) - k(t) - (mp.pi / mp.cosh(mp.pi * t) + mp.log(4))) for t in [0, 0.5, 1, 3, 10])
ctl_pass = ctl["Pi_quad"] < 1e-20 and ctl["k0_closed"] < 1e-25 and ctl["kernel_identity"] < 1e-25
log("controls:", {a: float(b) for a, b in ctl.items()}, "PASS" if ctl_pass else "FAIL")

# ---- tables on the grid ----
grid = np.round(np.arange(0, 60.0 + 1e-9, 0.01), 10)
Kg = np.array([float(K(t)) for t in grid])
Pig = np.array([float(Pi(t)) for t in grid])
log("K(0) =", Kg[0], " min K on grid =", Kg.min(), "at", grid[Kg.argmin()])

fine = np.round(np.arange(0, 60.0 + 1e-9, 0.0005), 10)


def tail_ok(d, c):
    # tau >= 60: K >= 2(log(tau/2pi) - 17/tau) + log 4 - sqrt2 log 2 (sech term >= 0); increasing in tau
    Kl = 2 * (np.log(60 / (2 * np.pi)) - 17 / 60) + np.log(4) - np.sqrt(2) * np.log(2)
    Pib = 2 * (60 * np.cosh(np.log(4) / 2) + 0.5 * np.sinh(np.log(4) / 2)) / (60 ** 2 + 0.25)
    rhs = np.abs(d).sum() + abs(c) * Pib
    return bool(Kl > rhs), float(Kl), float(rhs)


rows = []
best = None
for J in [10, 20, 40, 80]:
    s = np.log(4) + 0.05 * np.arange(1, J + 1)
    C = np.cos(np.outer(grid, s))
    # variables: d (J), c, m ; maximise m  <=>  minimise -m
    # constraint: -(C d + c Pi) + m <= K
    A = np.hstack([-C, -Pig[:, None], np.ones((len(grid), 1))])
    b = Kg
    bounds = [(-5, 5)] * J + [(-10, 10), (None, None)]
    obj = np.zeros(J + 2); obj[-1] = -1
    res = linprog(obj, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    if not res.success:
        log("J", J, "LP failed:", res.message); rows.append({"J": J, "lp": "fail"}); continue
    d, c, m = res.x[:J], res.x[J], res.x[J + 1]
    # fine-grid recheck (float64 for K on the fine grid via interpolation is not allowed: recompute K exactly)
    Kf = np.array([float(K(t)) for t in fine]) if J == 10 or best is None or m > best["m"] else None
    if Kf is not None:
        Pif = np.array([float(Pi(t)) for t in fine])
        vals = Kf + np.cos(np.outer(fine, s)) @ d + c * Pif
        fmin = float(vals.min()); fat = float(fine[vals.argmin()])
    else:
        fmin, fat = None, None
    tok, Kl, rhs = tail_ok(d, c)
    row = {"J": J, "m_lp": float(m), "c": float(c), "sum_abs_d": float(np.abs(d).sum()),
           "fine_min": fmin, "fine_argmin": fat, "tail_ok": tok, "tail_K_lower": Kl, "tail_rhs": rhs,
           "n_active": int((np.abs(d) > 1e-9).sum()), "d": [float(x) for x in d], "s": [float(x) for x in s]}
    rows.append(row)
    log(json.dumps({x: row[x] for x in ["J", "m_lp", "c", "sum_abs_d", "fine_min", "fine_argmin", "tail_ok", "n_active"]}))
    if best is None or m > best["m"]:
        best = {"m": float(m), "row": row}

json.dump({"controls": {a: float(b) for a, b in ctl.items()}, "rows": rows}, open(os.path.join(OUT, "data", "rows.json"), "w"),
          indent=1)

H = any(r.get("fine_min") is not None and r["fine_min"] >= 0.05 and r["tail_ok"] and r["J"] <= 40 for r in rows)
R = any(r["J"] == 80 and r.get("m_lp", 1) < 0 for r in rows)
verdict = "positive" if (H and ctl_pass) else ("negative" if (R and ctl_pass) else "inconclusive")
wall = time.time() - t0
commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write("# qi_four_magic — run\n\n## Proposal\nRegistered in `proposal.md` (commit 2c79f3b7) before any computation.\n\n## Run\n")
    f.write(f"- command: `sage -python compute/sage/qi_four_magic/qi_four_magic.py` ({platform.python_version()}, numpy "
            f"{np.__version__}, mpmath {mp.__version__}; {platform.platform()})\n- repo commit at the run: {commit}\n"
            f"- wall time: {wall:.1f} s\n")
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"# qi_four_magic — results (2026-11-11)\n\nVERDICT: {verdict}\n\n")
    f.write("Controls: " + ", ".join(f"{a} {float(b):.1e}" for a, b in ctl.items()) + (" (PASS)" if ctl_pass else " (FAIL)") + "\n\n")
    f.write("| J | LP margin m | c | Σ|d| | active | fine-grid min | at τ | tail τ ≥ 60 |\n|---|---|---|---|---|---|---|---|\n")
    for r in rows:
        if r.get("lp") == "fail":
            f.write(f"| {r['J']} | LP failed | | | | | | |\n"); continue
        fm = "-" if r["fine_min"] is None else f"{r['fine_min']:.4f}"
        fa = "-" if r["fine_argmin"] is None else f"{r['fine_argmin']:.4f}"
        f.write(f"| {r['J']} | {r['m_lp']:.4f} | {r['c']:.4f} | {r['sum_abs_d']:.4f} | {r['n_active']} | {fm} | {fa} | "
                f"{r['tail_ok']} ({r['tail_K_lower']:.3f} vs {r['tail_rhs']:.3f}) |\n")
log("VERDICT:", verdict, f"({wall:.1f} s)")
