"""Quick test (THERMAL.md section D): the doubling carry x -> 2x split into two measurable inequalities.
On even pole-free windows of level 2x (basis and matrices as thermal_split.py, at level 2x):
  Wext = T - (prime terms m <= x)        (= weilForm x g on a level-2x window: thermal part and the old primes)
  D    = prime terms x < m < 2x           (the new primes: weilForm (2x) g = weilForm x g - D(g))
  E    = T - k0 I                          (the Levy jump energy, PSD)
Carry split:  (H1) Wext >= alpha |g|^2 and (H2) D <= beta |g|^2 with beta <= alpha  ==>  W_{2x} >= 0.
Relative to the thermal form: (H1') Wext >= theta E, (H2') D <= theta' E with theta' <= theta.
Reports alpha = eigmin(Wext), beta = eigmax(D), theta = eigmin(Wext against E), theta' = eigmax(D against E), eigmin(W_{2x}).
Usage: sage -python <this> <J> <dps> <N> <x,x,...>
"""
import sys, os, json, time
from multiprocessing import get_context
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import thermal_split as ts

def task(t):
    import mpmath as mp
    import breathing_ladder as bl
    wb = bl.wb
    J, dps, N, xs = t
    mp.mp.dps = dps
    x = mp.mpf(xs)
    data = wb._load(ts.CACHE, mp, J)
    nodes = wb.gl_nodes(mp, N)
    Lv = bl.level_real(mp, data, nodes, mp.nstr(2 * x, 30), J)
    G, Ar, c = Lv["G"], Lv["Ar"], Lv["c"]
    old = mp.matrix(J, J); new = mp.matrix(J, J)
    for m, M in Lv["Pr"].items():
        if m <= x: old -= M
        else: new -= M
    red = ts.reduce(mp, G, c)
    T, Po, D = red(Ar), red(old), red(new)
    n = J - 1; I = mp.eye(n)
    k0 = mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi)
    Wext = T - Po; E = T - k0 * I
    eig = lambda M: sorted(mp.eigsy((M + M.T) / 2, eigvals_only=True))
    alpha = eig(Wext)[0]; beta = eig(D)[-1]
    def gen(A, B):
        L = mp.cholesky(B); Li = mp.inverse(L)
        return eig(Li * A * Li.T)
    theta = gen(Wext, E)[0]; thetap = gen(D, E)[-1]
    w2 = eig(Wext - D)[0]
    f = float
    return {"x": xs, "2x": f(2 * x), "new_primes": sorted(m for m in Lv["Pr"] if m > x), "alpha": f(alpha), "beta": f(beta),
            "theta": f(theta), "theta_p": f(thetap), "W2x_min": f(w2), "split_holds": bool(beta <= alpha), "rel_holds": bool(thetap <= theta)}

if __name__ == "__main__":
    J, dps, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    xs = sys.argv[4].split(",")
    with get_context('spawn').Pool(min(14, len(xs))) as pool:
        for r in pool.imap_unordered(task, [(J, dps, N, x) for x in xs]):
            print(json.dumps(r), flush=True)
