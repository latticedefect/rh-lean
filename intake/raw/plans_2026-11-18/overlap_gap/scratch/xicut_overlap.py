"""Quick test (not a receipt): the doors' own overlap |∫ θ xiCut(X)|, X = (log x)/2 − 1, on the basis.

The cut is the Lean one (Vendor/Whole/Nov17/KernelCut.lean): xiCut X u = xiKernel u * cutoff (X+1) X u, with
cutoff r s w = smoothTransition((r² − w²)/(r² − s²)) (Vendor/Whole/Nov08/Cutoff.lean) and Mathlib's smoothTransition
t = e^{−1/t}/(e^{−1/t} + e^{−1/(1−t)}) on (0, 1), 0 below, 1 above (kernel_null_overlap.eta is this function).
xiKernel u = Σ_{n≥1} 2(2π²n⁴e^{9|u|/2} − 3πn²e^{5|u|/2})e^{−πn²e^{2|u|}} (kernel_null_overlap.Phi is this function).
At X = a − 1, a = (log x)/2: the cut is xiKernel on [−(a−1), a−1] and goes to 0 at |w| = a; needs x ≥ e².

Form, basis and ground vectors as in cluster_gap.py (zeta, door_ground_states rung 1, the full even form, the first J
even Legendre modes of [−a, a], G-normalised eigenvectors, so θᵀGθ = ∫θ²). Printed per level: ∫ xiCut² by quadrature
and on the basis, the cut's energy per norm R, the lowest four eigenvalues, the overlap θ₀ᵀ G u = ∫ θ₀ xiCut (the
quantity in hov of riemannHypothesis_of_ground_overlap, θ₀ the basis's ground vector), and the cut's weights on the
lowest ten basis states.

CUT=sharp: the kernel on the whole window instead (the sharp cut at X = a).
Run from the repo root: [CUT=sharp] sage -python intake/raw/plans_2026-11-18/overlap_gap/scratch/xicut_overlap.py DPS J X1 X2 ...
"""
import sys, os, json, time
from multiprocessing import get_context

ROOT = os.getcwd()
SAGE = os.path.join(ROOT, "compute", "sage")
for _d in ("kernel_null_overlap", "edge_state_control", "dh_control", "breathing_ladder", "dedekind_gaussian",
           "widen_budget", "door_ground_states"):
    sys.path.insert(0, os.path.join(SAGE, _d))

CACHE = {64: ".lake/breathing/cache64.json", 80: ".lake/breathing/cache80.json"}
K = 10


def sharp_cut_coef(mp, kno, a, J):
    """First J even Legendre coefficients of the kernel itself on [−a, a] (sharp cut at the window's edge), and its
    ∫ over the window of the square. For θ vanishing outside the window, ∫ θ · this = ∫ θ xiKernel."""
    pan = kno.gl_panels(mp, 0, 1, 24, 40)
    c = [mp.mpf(0)] * J; n2 = mp.mpf(0)
    import widen_budget as wb
    for u, w in pan:
        hv = kno.Phi(mp, a * u)
        n2 += w * hv * hv
        P = wb.legendre_vals(mp, u, 2 * J)
        for i in range(J): c[i] += w * hv * P[2 * i] * (4 * i + 1)
    return c, 2 * a * n2


def lean_cut_coef(mp, kno, a, J):
    """First J even Legendre coefficients of xiCut(a − 1) on [−a, a], and ∫ xiCut² (quadrature)."""
    u0 = (a - 1) / a
    pan = kno.gl_panels(mp, 0, u0, 8, 40) + kno.gl_panels(mp, u0, 1, 24, 40)
    c = [mp.mpf(0)] * J; n2 = mp.mpf(0)
    import widen_budget as wb
    for u, w in pan:
        wv = a * u
        t = (a * a - wv * wv) / (a * a - (a - 1) ** 2)
        hv = kno.Phi(mp, wv) * kno.eta(mp, t)
        n2 += w * hv * hv
        if hv == 0: continue
        P = wb.legendre_vals(mp, u, 2 * J)
        for i in range(J): c[i] += w * hv * P[2 * i] * (4 * i + 1)
    return c, 2 * a * n2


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
    vals, vecs = dgs.eig_low(mp, F, G, J)
    u, n2 = (sharp_cut_coef if os.environ.get("CUT") == "sharp" else lean_cut_coef)(mp, kno, a, J)
    um = mp.matrix(u)
    Gu = G * um
    N = (um.T * Gu)[0]
    R = (um.T * F * um)[0] / N
    ov = [mp.fsum(v[i] * Gu[i] for i in range(J)) for v in vecs]
    return {"cut": os.environ.get("CUT", "lean"), "x": xs, "dps": dps, "J": J, "a": mp.nstr(a, 10), "int_xiCut2_quad": mp.nstr(n2, 12),
            "int_xiCut2_basis": mp.nstr(N, 12), "R": mp.nstr(R, 10),
            "mu": [mp.nstr(vals[j], 8) for j in range(4)],
            "overlap_theta0": mp.nstr(abs(ov[0]), 12), "overlap_theta0_sq_over_N": mp.nstr(ov[0] ** 2 / N, 12),
            "weights": [mp.nstr(ov[j] ** 2 / N, 6) for j in range(K)], "wall_s": round(time.time() - t0, 1)}


if __name__ == "__main__":
    dps, J = int(sys.argv[1]), int(sys.argv[2]); levels = sys.argv[3:]
    tasks = [(x, dps, J) for x in levels]
    with get_context("spawn").Pool(min(10, len(tasks))) as pool:
        for row in pool.imap_unordered(run, tasks, chunksize=1):
            print(json.dumps(row), flush=True)
