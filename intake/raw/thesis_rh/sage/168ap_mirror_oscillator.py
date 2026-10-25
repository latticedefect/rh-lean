"""
168ap_mirror_oscillator.py
Bench 168a' (registration in proof.md 2026-07-04, BEFORE this run):
the mirror-mode oscillator on the tapered even sections at L = log 5,
log 12. (i) adjointness residuals <Af,g> - <f,Adag g> under plain L^2,
A = d/dw - tanh(w/2)/2, Adag = -d/dw - tanh(w/2)/2, over the 167 mode
family; (ii) ||A(mirror)|| on the taper interior; (iii) pointwise
commutator identity [A,Adag] = sech^2(w/2)/2 on the grid (via action on
the mode family). All residuals raw. Data only. 2026-07-04.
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


data = {"NW": NW, "levels": {}}
for x_level in [5.0, 12.0]:
    L = float(np.log(x_level))
    ws = np.linspace(-L / 2.0, L / 2.0, NW)
    dw = ws[1] - ws[0]
    fvals = make_mode_vals(L, ws)
    n = len(fvals)
    th = 0.5 * np.tanh(ws / 2.0)

    def Aop(f):
        return np.gradient(f, dw) - th * f

    def Adag(f):
        return -np.gradient(f, dw) - th * f

    # (i) adjointness matrix residuals under plain L^2
    R = np.zeros((n, n))
    S = np.zeros((n, n))
    for i in range(n):
        Af = Aop(fvals[i])
        for j in range(n):
            a = float(np.trapz(Af * fvals[j], dx=dw))
            b = float(np.trapz(fvals[i] * Adag(fvals[j]), dx=dw))
            R[i, j] = a - b
            S[i, j] = abs(a) + abs(b)
    scale = float(np.max(S))
    rel = float(np.linalg.norm(R) / scale) if scale > 0 else None
    # (ii) A kills the mirror mode on the taper interior
    delta = min(L / 4.0, 0.25)
    interior = np.abs(ws) <= (L / 2.0 - delta - 5 * dw)
    Amirror = Aop(fvals[0])
    kill = float(np.max(np.abs(Amirror[interior])))
    mirror_scale = float(np.max(np.abs(fvals[0])))
    # (iii) commutator pointwise on the mode family (interior)
    comm_target = 0.5 / np.cosh(ws / 2.0) ** 2
    comm_res = []
    for f in fvals:
        lhs = Aop(Adag(f)) - Adag(Aop(f))
        rhs = comm_target * f
        comm_res.append(float(np.max(np.abs((lhs - rhs)[interior]))
                              / max(np.max(np.abs(rhs[interior])), 1e-300)))
    lvl = {"L": L, "adjoint_rel_residual": rel, "adjoint_scale": scale,
           "A_kills_mirror_interior_max": kill,
           "A_kills_mirror_relative": kill / mirror_scale,
           "commutator_rel_residuals": comm_res}
    data["levels"]["%g" % x_level] = lvl
    print("  x=%g: adjoint rel %.3e | A(mirror) interior rel %.3e | "
          "commutator max rel %.3e"
          % (x_level, rel, kill / mirror_scale, max(comm_res)), flush=True)

data["runtime_seconds"] = float(time.time() - T0)
os.makedirs(OUTDIR, exist_ok=True)
with open(os.path.join(OUTDIR, "168ap_mirror_oscillator.json"), "w") as f:
    json.dump({"data": data}, f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/168ap_mirror_oscillator.json  (%.0fs)" % data["runtime_seconds"])
