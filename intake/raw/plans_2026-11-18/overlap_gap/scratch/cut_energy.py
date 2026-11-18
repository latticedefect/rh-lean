"""Quick test (not a receipt): the cut kernel of xi against the gap of the zeta form, level by level.

For each level x: the full even form F = M + 2 c c^T of door_ground_states (rung 1, zeta) on the first J even
Legendre modes of the window [-a, a], a = log(x)/2, its Gram G, the two lowest eigenvalues mu0 < mu1, and the
coefficients u of the cut kernel h(w) = Phi(w) eta((a - |w|)/(a/4)) (kernel_null_overlap.cut_coef: the kernel of
xi tapered smoothly on the outer quarter of the window; not the Lean xiCut, which is a different cut).
Printed: N = u^T G u, the Rayleigh quotient R = u^T F u / N, r = (R - mu0)/(mu1 - mu0), and the overlap
ov2 = (theta . u)^2 / N with the unit ground vector theta.
On the span of the basis, W(u) >= mu0 N + (mu1 - mu0)(N - (theta.u)^2) holds exactly, so the door's hq holds there
with Delta = mu1 - mu0 and delta^2 = (1 - r) N exactly when r < 1.

Run from the repo root: sage -python intake/raw/plans_2026-11-18/overlap_gap/scratch/cut_energy.py DPS J X1 X2 ...
"""
import sys, os, json, time
from multiprocessing import get_context

ROOT = os.getcwd()
SAGE = os.path.join(ROOT, "compute", "sage")
for _d in ("kernel_null_overlap", "edge_state_control", "dh_control", "breathing_ladder", "dedekind_gaussian",
           "widen_budget", "door_ground_states"):
    sys.path.insert(0, os.path.join(SAGE, _d))

CACHE = {64: ".lake/breathing/cache64.json", 80: ".lake/breathing/cache80.json"}


def run(task):
    xs, dps, J = task
    import mpmath as mp
    import widen_budget as wb, door_ground_states as dgs, kernel_null_overlap as kno
    mp.mp.dps = dps
    t0 = time.time()
    nodes = wb.gl_nodes(mp, 360)
    data = dgs.load(CACHE[J], mp, J)
    L = dgs.level_par(mp, data, nodes, xs, J, 0)
    M, _ = dgs.form_M(mp, data, nodes, xs, J, L, 1)
    cv = L["c"]; F = M + 2 * (cv * cv.T); G = L["G"]; a = L["a"]
    vals, vecs = dgs.eig_low(mp, F, G, 3)
    u, n2 = kno.cut_coef(mp, lambda w: kno.Phi(mp, w), a, J)
    um = mp.matrix(u)
    N = (um.T * G * um)[0]
    W = (um.T * F * um)[0]
    th = mp.matrix(vecs[0])
    ov = (th.T * G * um)[0]
    R = W / N
    mu0, mu1, mu2 = vals
    r = (R - mu0) / (mu1 - mu0)
    return {"x": xs, "dps": dps, "J": J, "a": mp.nstr(a, 8), "mu0": mp.nstr(mu0, 10), "mu1": mp.nstr(mu1, 10),
            "mu2": mp.nstr(mu2, 10), "N": mp.nstr(N, 12), "int_h2": mp.nstr(n2, 12), "R": mp.nstr(R, 10),
            "r": mp.nstr(r, 10), "ov2": mp.nstr(ov * ov / N, 12), "one_minus_ov2": mp.nstr(1 - ov * ov / N, 6),
            "wall_s": round(time.time() - t0, 1)}


if __name__ == "__main__":
    dps, J = int(sys.argv[1]), int(sys.argv[2]); levels = sys.argv[3:]
    tasks = [(x, dps, J) for x in levels]
    with get_context("spawn").Pool(min(10, len(tasks))) as pool:
        for row in pool.imap_unordered(run, tasks, chunksize=1):
            print(json.dumps(row), flush=True)
