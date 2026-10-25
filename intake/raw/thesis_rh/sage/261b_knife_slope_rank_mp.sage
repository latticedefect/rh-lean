"""
261b_knife_slope_rank_mp.sage (2026-09-01)

High-precision version of 261: lambda_min(x) and lambda_2(x) of the truncated
Weil form in the cosine basis (N = 28), every matrix entry by mpmath quadrature
at 40 digits (255's ritz_mp machinery), on x in {3.5, 3.75, ..., 6.0, 6.5, 7.0,
7.5}; local slopes of log10(lambda_min); tooth-group rank per point.
Receipt _out/261b_knife_slope_rank_mp.json
"""
import json, os, time
import numpy as np
import mpmath as mp

os.makedirs("_out", exist_ok=True)
OUT = "_out/261b_knife_slope_rank_mp.json"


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


def is_prime(n):
    return n >= 2 and all(n % p for p in range(2, int(n ** 0.5) + 1))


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


def eigs_mp(x, N, dps=40):
    mp.mp.dps = dps
    x = mp.mpf(x)
    L = mp.log(x)
    a = L / 2
    K0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    tail = mp.quad(rho_mp, [L, mp.inf])
    Gd = [2 * a if j == 0 else a for j in range(N)]
    P = [(-1) ** j * mp.sinh(a / 2) / ((j * mp.pi / a) ** 2 + mp.mpf(1) / 4) for j in range(N)]
    pts = [L * mp.mpf(k) / 16 for k in range(17)]
    ns = [n for n in range(2, int(mp.floor(x)) + 1) if vonMangoldt_mp(n) > 0]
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
    return float(E[0]), float(E[1]), float(E[2]), ns


if __name__ == "__main__":
    t0 = time.time()
    xs = [3.5, 3.75, 4.0, 4.25, 4.5, 4.75, 5.0, 5.25, 5.5, 5.75, 6.0, 6.5, 7.0, 7.5]
    rows = []
    for x in xs:
        l1, l2, l3, ns = eigs_mp(x, 28)
        rank = sum(1 for n in ns if is_prime(n))
        rows.append(dict(x=x, teeth=ns, rank=rank, lam_min=l1, lam_2=l2, lam_3=l3,
                         elapsed_s=time.time() - t0))
        print(json.dumps(rows[-1]), flush=True)
        with open(OUT, "w") as f:
            json.dump(dict(rows=rows), f, indent=1)
    slopes = []
    for r0, r1 in zip(rows[:-1], rows[1:]):
        if r0["lam_min"] > 0 and r1["lam_min"] > 0:
            slopes.append(dict(x0=r0["x"], x1=r1["x"], rank0=r0["rank"], rank1=r1["rank"],
                               slope=(np.log10(r1["lam_min"]) - np.log10(r0["lam_min"])) / (r1["x"] - r0["x"])))
    with open(OUT, "w") as f:
        json.dump(dict(rows=rows, slopes=slopes, elapsed_s=time.time() - t0), f, indent=1, default=float)
    for s in slopes:
        print(f'[{s["x0"]}, {s["x1"]}] rank {s["rank0"]}->{s["rank1"]}: {s["slope"]:.2f} decades/unit', flush=True)
