"""
168a_seam_design_equation.py
Socket 1's design-equation bench (registration in proof.md, 2026-07-04,
BEFORE this run): on the 167 mode family at L = log 5, log 12, for each
candidate weight mu in {1, cosh(w), 2cosh(w), cosh^2(w/2)} and seam s in
{2cosh(2w), cosh(w), e^{2w}}, measure the adjointness residual matrix
R_ij = <L f_i, f_j>_mu - <f_i, s f_j>_mu   (L = -d^2/dw^2)
and report ||R|| (fro, relative to scale) raw for every (mu, s) pair.
Data only; the numbers decide the seam. 2026-07-04.
"""
import numpy as np
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

NW = 16001


def smooth_transition(t):
    t = np.clip(t, 0.0, 1.0)
    a = np.exp(-1.0 / np.maximum(t, 1e-300))
    b = np.exp(-1.0 / np.maximum(1.0 - t, 1e-300))
    return a / (a + b)


def contdiff_bump(L, w):
    delta = min(L / 4.0, 0.25)
    aw = np.abs(w)
    inner = L / 2.0 - delta
    t = (L / 2.0 - aw) / delta
    out = np.where(aw <= inner, 1.0, smooth_transition(t))
    return np.where(aw >= L / 2.0, 0.0, out)


def make_mode_vals(L, ws):
    vals = [np.cosh(ws / 2.0) * contdiff_bump(L, ws)]
    for j in range(1, 6):
        vals.append(np.cos(2.0 * j * ws) * contdiff_bump(L, ws))
    return vals


WEIGHTS = {
    "1": lambda w: np.ones_like(w),
    "cosh_w": lambda w: np.cosh(w),
    "2cosh_w": lambda w: 2.0 * np.cosh(w),
    "cosh_sq_half": lambda w: np.cosh(w / 2.0) ** 2,
}
SEAMS = {
    "2cosh_2w": lambda w: 2.0 * np.cosh(2.0 * w),
    "cosh_w": lambda w: np.cosh(w),
    "exp_2w": lambda w: np.exp(2.0 * w),
}

data = {"NW": NW, "levels": {}}
for x_level in [5.0, 12.0]:
    L = float(np.log(x_level))
    ws = np.linspace(-L / 2.0, L / 2.0, NW)
    dw = ws[1] - ws[0]
    fvals = make_mode_vals(L, ws)
    n = len(fvals)
    # L f = -f'' by second differences (interior; taper is smooth, ends are 0)
    Lf = []
    for f in fvals:
        d2 = np.gradient(np.gradient(f, dw), dw)
        Lf.append(-d2)
    lvl = {"L": L, "pairs": {}}
    for wname, wfun in WEIGHTS.items():
        mu = wfun(ws)
        for sname, sfun in SEAMS.items():
            sv = sfun(ws)
            R = np.zeros((n, n))
            S1 = np.zeros((n, n))
            for i in range(n):
                for j in range(n):
                    a = float(np.trapz(Lf[i] * fvals[j] * mu, dx=dw))
                    b = float(np.trapz(fvals[i] * sv * fvals[j] * mu, dx=dw))
                    R[i, j] = a - b
                    S1[i, j] = abs(a) + abs(b)
            scale = float(np.max(S1))
            lvl["pairs"]["%s|%s" % (wname, sname)] = {
                "residual_fro": float(np.linalg.norm(R)),
                "scale": scale,
                "relative": float(np.linalg.norm(R) / scale) if scale > 0 else None,
                "R": R.tolist(),
            }
            print("  x=%g mu=%-12s s=%-9s rel-residual %.3e"
                  % (x_level, wname, sname,
                     lvl["pairs"]["%s|%s" % (wname, sname)]["relative"]),
                  flush=True)
    data["levels"]["%g" % x_level] = lvl

# also report the L-symmetry defect per weight (L self-adjoint under mu?)
for x_level in [5.0, 12.0]:
    L = float(np.log(x_level))
    ws = np.linspace(-L / 2.0, L / 2.0, NW)
    dw = ws[1] - ws[0]
    fvals = make_mode_vals(L, ws)
    Lf = []
    for f in fvals:
        d2 = np.gradient(np.gradient(f, dw), dw)
        Lf.append(-d2)
    n = len(fvals)
    for wname, wfun in WEIGHTS.items():
        mu = wfun(ws)
        A = np.zeros((n, n))
        for i in range(n):
            for j in range(n):
                A[i, j] = float(np.trapz(Lf[i] * fvals[j] * mu, dx=dw))
        sym = float(np.linalg.norm(A - A.T) / max(np.linalg.norm(A), 1e-300))
        data["levels"]["%g" % x_level].setdefault("L_symmetry_defect", {})[wname] = sym
        print("  x=%g mu=%-12s L-symmetry defect %.3e" % (x_level, wname, sym),
              flush=True)

data["runtime_seconds"] = float(time.time() - T0)
os.makedirs(OUTDIR, exist_ok=True)
with open(os.path.join(OUTDIR, "168a_seam_design_equation.json"), "w") as f:
    json.dump({"data": data}, f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/168a_seam_design_equation.json  (%.0fs)" % data["runtime_seconds"])
