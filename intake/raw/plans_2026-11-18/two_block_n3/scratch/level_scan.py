"""level_scan (quick test): the lowest photon-free eigenvalues of the level-x form for real x (widen_budget.level's body with
x real: a = log(x)/2, the prime powers m < x; exact autocorrelation cache), to see what happens at and near x = 4.
Usage: sage -python level_scan.py <cache.json> <J> <dps> <x0> <x1> <step>"""
import sys, os, math
import mpmath as mp
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *[".."] * 5))
sys.path.insert(0, os.path.join(ROOT, "compute", "sage", "widen_budget"))
import widen_budget as wb

def level_real(mp, data, nodes, x, J):
    a = mp.log(x) / 2; K = 4 * J + 2
    mu0 = mp.mpf(0); nu = [mp.mpf(0)] * K
    for s, w in nodes:
        vv = s + 1; den = -mp.expm1(-2 * a * vv)
        mu0 += w * (mp.expm1(-2 * a * vv) - mp.expm1(-a * vv / 2)) / den
        k1 = w * mp.exp(-a * vv / 2) * vv / den
        Pk = wb.legendre_vals(mp, s, K - 1)
        for k in range(K): nu[k] += k1 * Pk[k]
    mu0 *= 2 * a; nu = [-2 * a * t for t in nu]
    C0 = -(mp.euler + mp.log(mp.pi) + mp.log(-mp.expm1(-4 * a)))
    ms = [m for m in range(2, math.ceil(float(x))) if wb.mangoldt(m) and m < x]
    pv = {m: (mp.log(wb.mangoldt(m)) / mp.sqrt(m), mp.log(m) / a, wb.legendre_vals(mp, mp.log(m) / a - 1, K - 1)) for m in ms}
    A = mp.matrix(J, J); G = [a * data[(i, i)][0] for i in range(J)]
    for i in range(J):
        for j in range(i, J):
            f0, leg = data[(i, j)]
            v = a * (f0 * (mu0 + C0) + mp.fsum(leg[k] * nu[k] for k in range(len(leg))))
            for m in ms:
                cm, vm, Pm = pv[m]
                v += -2 * a * cm * (f0 + vm * mp.fsum(leg[k] * Pm[k] for k in range(len(leg))))
            A[i, j] = A[j, i] = v
    c = [mp.mpf(0)] * J
    for u, w in nodes:
        P = wb.legendre_vals(mp, u, 2 * J); h = mp.cosh(a * u / 2)
        for i in range(J): c[i] += w * P[2 * i] * h
    d = [1 / mp.sqrt(g) for g in G]
    for i in range(J):
        for j in range(J): A[i, j] *= d[i] * d[j]
    cm = mp.matrix([a * c[i] * d[i] for i in range(J)])
    Z = []
    for k in range(J):
        v = mp.matrix([1 if i == k else 0 for i in range(J)])
        for w in [cm / mp.norm(cm)] + Z: v = v - (w.T * v)[0] * w
        if mp.norm(v) > mp.mpf(10) ** (-mp.mp.dps // 3) and len(Z) < J - 1: Z.append(v / mp.norm(v))
    Zm = mp.matrix(J, J - 1)
    for k, v in enumerate(Z):
        for i in range(J): Zm[i, k] = v[i]
    return sorted(mp.eigsy(Zm.T * A * Zm, eigvals_only=True)), ms

if __name__ == "__main__":
    cache, J, dps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    x0, x1, st = (mp.mpf(t) for t in sys.argv[4:7])
    mp.mp.dps = dps
    data = wb._load(cache, mp, J); nodes = wb.gl_nodes(mp, 300)
    x = x0
    while x <= x1 + st / 2:
        ev, ms = level_real(mp, data, nodes, x, J)
        print(f"x={mp.nstr(x, 6)} primes<x {ms}: " + "  ".join(mp.nstr(e, 5) for e in ev[:5]), flush=True)
        x += st
