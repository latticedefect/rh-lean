"""
261_knife_slope_rank.sage (2026-09-01)

lambda_min(x) of the truncated Weil form on the fine grid x in
{3.5, 3.75, ..., 6.0, 6.5, 7.0, 7.5} (cosine basis N=32, mpmath eigsy at 40
digits, w-space matrices as in 255), and the local slope of log10(lambda)
between consecutive grid points; teeth and the rank of the tooth group
(number of distinct primes <= x) per point. Receipt _out/261_knife_slope_rank.json
"""
import json, os, time
import numpy as np
import mpmath as mp
from numpy.polynomial.legendre import leggauss

os.makedirs("_out", exist_ok=True)
OUT = "_out/261_knife_slope_rank.json"
mp.mp.dps = 20
K0f = float(mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi))


def rho_mp(u):
    u = mp.mpf(u)
    return 2 * mp.exp(-u / 2) / (1 - mp.exp(-2 * u))


def rho_tail(L):
    return float(mp.quad(rho_mp, [mp.mpf(L), mp.inf]))


def vonMangoldt(n):
    if n < 2:
        return 0.0
    m, p = n, 2
    while p * p <= m:
        if m % p == 0:
            k = m
            while k % p == 0:
                k //= p
            return float(np.log(p)) if k == 1 else 0.0
        p += 1
    return float(np.log(m))


def is_prime(n):
    return n >= 2 and all(n % p for p in range(2, int(n ** 0.5) + 1))


NGL = 3000
_s, _ws = leggauss(NGL)
_s = 0.5 * (_s + 1.0)
_ws = 0.5 * _ws


def rho_np(u):
    return 2.0 * np.exp(-u / 2.0) / (-np.expm1(-2.0 * u))


def A_ij_np(i, j, u, a):
    al = i * np.pi / a
    be = j * np.pi / a
    lo = -a
    hi = a - u
    if i == 0 and j == 0:
        I1 = hi - lo
    else:
        s = al + be
        I1 = (np.sin(s * hi + be * u) - np.sin(s * lo + be * u)) / s
    if i == j:
        I2 = (hi - lo) * np.cos(be * u)
    else:
        d = al - be
        I2 = (np.sin(d * hi - be * u) - np.sin(d * lo - be * u)) / d
    return 0.5 * (I1 + I2)


def build_M(x, N):
    L = float(np.log(x))
    a = L / 2
    Gd = np.array([2 * a if j == 0 else a for j in range(N)])
    P = np.array([(-1) ** j * np.sinh(a / 2) / ((j * np.pi / a) ** 2 + 0.25) for j in range(N)])
    u = L * _s ** 2
    wu = _ws * 2 * L * _s
    r = rho_np(u) * wu
    tail = rho_tail(L)
    E = np.zeros((N, N))
    for i in range(N):
        for j in range(i, N):
            gij = Gd[i] if i == j else 0.0
            E[i, j] = E[j, i] = np.sum(r * (gij - A_ij_np(i, j, u, a))) + gij * tail
    ns = [n for n in range(2, int(np.floor(x)) + 1) if vonMangoldt(n) > 0]
    comb = np.zeros((N, N))
    Sx = 0.0
    for n in ns:
        w = vonMangoldt(n) / np.sqrt(n)
        Sx += w
        t = float(np.log(n))
        for i in range(N):
            for j in range(i, N):
                gij = Gd[i] if i == j else 0.0
                A = 0.0 if t >= 2 * a else A_ij_np(i, j, np.array([t]), a)[0]
                comb[i, j] += 2 * w * (gij - A)
                if i != j:
                    comb[j, i] = comb[i, j]
    Q = 2 * np.outer(P, P) + E + comb + (K0f - 2 * Sx) * np.diag(Gd)
    Ginvh = np.diag(1 / np.sqrt(Gd))
    M = Ginvh @ Q @ Ginvh
    return 0.5 * (M + M.T), ns


def lam_min_mp(M, dps=40):
    N = M.shape[0]
    mp.mp.dps = dps
    Mmp = mp.matrix(N, N)
    for i in range(N):
        for j in range(N):
            Mmp[i, j] = mp.mpf(float(M[i, j]))
    E = mp.eigsy(Mmp, eigvals_only=True)
    vals = sorted(float(e) for e in E)
    mp.mp.dps = 20
    return vals[0], vals[1]


if __name__ == "__main__":
    t0 = time.time()
    xs = [3.5, 3.75, 4.0, 4.25, 4.5, 4.75, 5.0, 5.25, 5.5, 5.75, 6.0, 6.5, 7.0, 7.5]
    rows = []
    for x in xs:
        M, ns = build_M(x, 32)
        l1, l2 = lam_min_mp(M)
        rank = sum(1 for n in ns if is_prime(n))
        rows.append(dict(x=x, teeth=ns, rank=rank, lam_min=l1, lam_2=l2, elapsed_s=time.time() - t0))
        print(json.dumps(rows[-1]), flush=True)
    slopes = []
    for r0, r1 in zip(rows[:-1], rows[1:]):
        if r0["lam_min"] > 0 and r1["lam_min"] > 0:
            slopes.append(dict(x0=r0["x"], x1=r1["x"],
                               slope_decades_per_unit=(np.log10(r1["lam_min"]) - np.log10(r0["lam_min"])) / (r1["x"] - r0["x"])))
    out = dict(rows=rows, slopes=slopes, elapsed_s=time.time() - t0)
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=float)
    for s in slopes:
        print(f'[{s["x0"]}, {s["x1"]}]: {s["slope_decades_per_unit"]:.2f} decades/unit')
