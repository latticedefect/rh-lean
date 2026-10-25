"""
264_knife_law_large_x.sage (2026-09-01)

lambda_min(x), lambda_2, lambda_3 of the truncated Weil form (cosine basis,
N in {28, 40}) at x in {8, 10, 12, 15, 20, 25, 30}, every entry by mpmath
quadrature (64 pieces) at dps = 5x + 40; local slopes of log10(lambda_min).
Receipt _out/264_knife_law_large_x.json
"""
import json, os, sys, time
import numpy as np
import mpmath as mp

os.makedirs("_out", exist_ok=True)
OUT = "_out/264_knife_law_large_x.json"


def vonMangoldt_mp(n):
    m, p = n, 2
    while p * p <= m:
        if m % p == 0:
            k = m
            while k % p == 0:
                k //= p
            return mp.log(p) if k == 1 else mp.mpf(0)
        p += 1
    return mp.log(m) if n >= 2 else mp.mpf(0)


def rho_mp(u):
    u = mp.mpf(u)
    return 2 * mp.exp(-u / 2) / (1 - mp.exp(-2 * u))


def A_ij_mp(i, j, u, a):
    u = mp.mpf(u)
    if u >= 2 * a:
        return mp.mpf(0)
    al = i * mp.pi / a
    be = j * mp.pi / a
    lo, hi = -a, a - u
    if i == 0 and j == 0:
        I1 = hi - lo
    else:
        s_ = al + be
        I1 = (mp.sin(s_ * hi + be * u) - mp.sin(s_ * lo + be * u)) / s_
    if i == j:
        I2 = (hi - lo) * mp.cos(be * u)
    else:
        d_ = al - be
        I2 = (mp.sin(d_ * hi - be * u) - mp.sin(d_ * lo - be * u)) / d_
    return (I1 + I2) / 2


def eigs_mp(x, N, dps, npieces=64):
    mp.mp.dps = dps
    xm = mp.mpf(x)
    L = mp.log(xm)
    a = L / 2
    K0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    tail = mp.quad(rho_mp, [L, mp.inf])
    Gd = [2 * a if j == 0 else a for j in range(N)]
    P = [(-1) ** j * mp.sinh(a / 2) / ((j * mp.pi / a) ** 2 + mp.mpf(1) / 4) for j in range(N)]
    pts = [L * mp.mpf(k) / npieces for k in range(npieces + 1)]
    ns = [n for n in range(2, int(mp.floor(xm)) + 1) if vonMangoldt_mp(n) > 0]
    wts = {n: vonMangoldt_mp(n) / mp.sqrt(n) for n in ns}
    Sx = sum(wts.values())
    Q = mp.matrix(N, N)
    for i in range(N):
        for j in range(i, N):
            gij = Gd[i] if i == j else mp.mpf(0)
            e = mp.quad(lambda u: rho_mp(u) * (gij - A_ij_mp(i, j, u, a)), pts) + gij * tail
            c = mp.mpf(0)
            for n, wn in wts.items():
                c += 2 * wn * (gij - A_ij_mp(i, j, mp.log(n), a))
            val = 2 * P[i] * P[j] + e + c + (K0 - 2 * Sx) * gij
            Q[i, j] = val
            Q[j, i] = val
    D = mp.diag([1 / mp.sqrt(Gd[j]) for j in range(N)])
    M = D * Q * D
    E = sorted(mp.eigsy(M, eigvals_only=True))
    return [mp.nstr(E[k], 8) for k in range(3)], [float(E[k]) for k in range(3)], len(ns)


if __name__ == "__main__":
    t0 = time.time()
    xs = [float(v) for v in sys.argv[1:]] or [8, 10, 12, 15, 20, 25, 30]
    rows = []
    for x in xs:
        dps = int(5 * x + 40)
        for N in (28, 40):
            strs, vals, nteeth = eigs_mp(x, N, dps)
            rows.append(dict(x=x, N=N, dps=dps, n_teeth=nteeth, lam_str=strs, lam=vals,
                             elapsed_s=time.time() - t0))
            print(json.dumps(rows[-1]), flush=True)
            with open(OUT, "w") as f:
                json.dump(dict(rows=rows), f, indent=1)
    with open(OUT, "w") as f:
        json.dump(dict(rows=rows, elapsed_s=time.time() - t0), f, indent=1)
