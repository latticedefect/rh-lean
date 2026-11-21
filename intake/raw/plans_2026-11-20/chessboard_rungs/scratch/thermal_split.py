"""Quick test (THERMAL.md section B): the split weilForm = T - P_x on even pole-free windows of level x.
Reuses unchanged compute/sage/breathing_ladder/breathing_ladder.level_real (G, Ar = T, Pr[m] = -(prime term of m)),
widen_budget's _load / gl_nodes and the Legendre cache .lake/breathing/cache64.json (as 2026-11-16_golden_low_levels).
In the G-orthonormal coordinates of the pole-free subspace {c^T v = 0} (the Householder reduction of widen_budget.cmin):
  T  : archimedean form (1/pi) int ghat^2 k  (= the record's floorTerm, since deriv theta = k/2)
  P  : the prime form 2 sum_{n<=x} Lambda(n) n^{-1/2} A_g(log n)  (= flipTerm)
  W  = T - P (the Weil form on pole-free windows)
  E  = T - k0 I   (Levy jump energy, PSD: sealed arch_eq_levy / arch_ge_k0)
  Q  = W + (2 S_x - k0) I = E + C_x  (the ground-state reference, PSD: sealed weilForm_eq_ground_state)
Reported: eig_min(T), #neg(T), eig_min(W), eig_min(E), rE = lambda_max of (P - k0) against E (Weil <=> rE <= 1),
rQ = (2S_x - k0)/eig_min(Q) (Weil <=> rQ <= 1), rT = lambda_max(P against T) where T is positive definite.
Usage (repo root): sage -python <this> <J> <dps> <N> <x,x,...>   -> prints one JSON line per level
"""
import sys, os, json, time
from multiprocessing import get_context
R = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *(['..'] * 5)))
sys.path.insert(0, os.path.join(R, 'compute', 'sage', 'breathing_ladder'))
CACHE = os.path.join(R, '.lake', 'breathing', 'cache64.json')

def reduce(mp, G, c):
    J = G.rows
    L = mp.cholesky(G); Li = mp.inverse(L)
    b = Li * c; nb2 = mp.fsum(b[i] ** 2 for i in range(J))
    hv = b.copy(); hv[0] += mp.sign(b[0]) * mp.sqrt(nb2)
    H = mp.eye(J) - 2 * (hv * hv.T) / mp.fsum(hv[i] ** 2 for i in range(J))
    def red(M):
        C = H * (Li * M * Li.T) * H
        Cs = mp.matrix(J - 1, J - 1)
        for i in range(1, J):
            for j in range(1, J): Cs[i - 1, j - 1] = (C[i, j] + C[j, i]) / 2
        return Cs
    return red

def gmax(mp, A, B):
    """largest eigenvalue of A against positive definite B."""
    L = mp.cholesky(B); Li = mp.inverse(L)
    M = Li * A * Li.T; M = (M + M.T) / 2
    return max(mp.eigsy(M, eigvals_only=True))

def task(t):
    import mpmath as mp
    import breathing_ladder as bl
    wb = bl.wb
    J, dps, N, xs = t
    mp.mp.dps = dps
    t0 = time.time()
    data = wb._load(CACHE, mp, J)
    nodes = wb.gl_nodes(mp, N)
    Lv = bl.level_real(mp, data, nodes, xs, J)
    G, Ar, c = Lv["G"], Lv["Ar"], Lv["c"]
    P = mp.matrix(J, J)
    for m, M in Lv["Pr"].items(): P -= M
    red = reduce(mp, G, c)
    T, Pc = red(Ar), red(P)
    n = J - 1
    I = mp.eye(n)
    k0 = mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi)
    x = mp.mpf(xs)
    S = mp.fsum(mp.log(wb.mangoldt(m)) / mp.sqrt(m) for m in range(2, int(mp.floor(x)) + 1) if wb.mangoldt(m) and m < x)
    eT = sorted(mp.eigsy(T, eigvals_only=True))
    W = T - Pc
    eW = sorted(mp.eigsy(W, eigvals_only=True))
    E = T - k0 * I
    eE = sorted(mp.eigsy(E, eigvals_only=True))
    eP = sorted(mp.eigsy(Pc, eigvals_only=True))
    rE = gmax(mp, Pc - k0 * I, E)
    lamQ = eW[0] + 2 * S - k0
    rQ = (2 * S - k0) / lamQ
    rT = gmax(mp, Pc, T) if eT[0] > 0 else None
    f = lambda v: float(v)
    return {"x": xs, "J": J, "dps": dps, "N": N, "k0": f(k0), "S_x": f(S), "primes": sorted(Lv["Pr"].keys()),
            "T_min": f(eT[0]), "T_neg": sum(1 for v in eT if v < 0), "T_low": [f(v) for v in eT[:4]],
            "W_min": f(eW[0]), "W_low": [f(v) for v in eW[:3]], "E_min": f(eE[0]),
            "P_min": f(eP[0]), "P_max": f(eP[-1]), "rE": f(rE), "lamQ": f(lamQ), "rQ": f(rQ),
            "rT": (f(rT) if rT is not None else None), "wall_s": round(time.time() - t0, 1)}

if __name__ == "__main__":
    J, dps, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    xs = sys.argv[4].split(",")
    with get_context('spawn').Pool(min(14, len(xs))) as pool:
        for r in pool.imap_unordered(task, [(J, dps, N, x) for x in xs]):
            print(json.dumps(r), flush=True)
