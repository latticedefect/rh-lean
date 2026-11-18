"""Quick test (not a receipt): the gap above the lowest k states instead of above the bottom one.

Same form, basis and cut as cut_energy.py (zeta, door_ground_states rung 1, the cut of kernel_null_overlap). All J
eigenpairs (mu_j, theta_j) of F against G; the cut's weights w_j = (theta_j . u)^2 / N, N = u^T G u.
If the lowest k states were one degenerate eigenspace at the bottom, the door could take the cut's normalised
projection onto it as the ground state, with overlap^2/N = sum_{j<k} w_j, and the gap bound would read
  sum_{j<k} w_j >= 1 - r_k,  r_k = (R - mu_0)/(mu_k - mu_0),  R = u^T F u / N.
Printed per level and k = 1..10: mu_k, r_k, the cluster weight sum_{j<k} w_j; and per state j < 10: w_j and its
energy share mu_j w_j / R.

Run from the repo root: sage -python intake/raw/plans_2026-11-18/overlap_gap/scratch/cluster_gap.py DPS J X1 X2 ...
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
    u, n2 = kno.cut_coef(mp, lambda w: kno.Phi(mp, w), a, J)
    um = mp.matrix(u)
    Gu = G * um
    N = (um.T * Gu)[0]
    R = (um.T * F * um)[0] / N
    w = [mp.fsum(v[i] * Gu[i] for i in range(J)) ** 2 / N for v in vecs]
    mu0 = vals[0]
    rows = []
    for k in range(1, K + 1):
        rows.append({"k": k, "mu_k": mp.nstr(vals[k], 6), "r_k": mp.nstr((R - mu0) / (vals[k] - mu0), 6),
                     "cluster_w": mp.nstr(mp.fsum(w[:k]), 10), "one_minus_cluster_w": mp.nstr(1 - mp.fsum(w[:k]), 6)})
    states = [{"j": j, "mu_j": mp.nstr(vals[j], 6), "w_j": mp.nstr(w[j], 6), "energy_share": mp.nstr(vals[j] * w[j] / R, 6)}
              for j in range(K)]
    return {"x": xs, "dps": dps, "J": J, "R": mp.nstr(R, 10), "sum_w": mp.nstr(mp.fsum(w), 12),
            "sum_mu_w_over_R": mp.nstr(mp.fsum(vals[j] * w[j] for j in range(J)) / R, 12),
            "clusters": rows, "states": states, "wall_s": round(time.time() - t0, 1)}


if __name__ == "__main__":
    dps, J = int(sys.argv[1]), int(sys.argv[2]); levels = sys.argv[3:]
    tasks = [(x, dps, J) for x in levels]
    with get_context("spawn").Pool(min(10, len(tasks))) as pool:
        for row in pool.imap_unordered(run, tasks, chunksize=1):
            print(json.dumps(row), flush=True)
