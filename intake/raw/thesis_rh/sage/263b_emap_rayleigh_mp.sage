"""
263b_emap_rayleigh_mp.sage (2026-09-01)

Rayleigh quotients of the level-x Weil form (cosine basis N=28, mpmath 40
digits) restricted to (i) the 3-dim span of the even parts of E-image
restrictions g_s(w) = e^{w/2} sum_n f_s(n e^w), f_s(v) = v^2 (v^2 - c_s)
exp(-pi v^2/s^2), s in {0.5, 1, 2}, and (ii) the 3-dim span of generic bumps
cos(pi w/(2 b))^4, b in {a, 0.8 a, 0.6 a}; both projected onto the cosine
basis by mp.quad at 40 digits. Reports the smallest eigenvalue of each
restriction against lambda_min(x), x in {4, 5, 6}.
Receipt _out/263b_emap_rayleigh_mp.json
"""
import json, os, time
import numpy as np
import mpmath as mp

os.makedirs("_out", exist_ok=True)
OUT = "_out/263b_emap_rayleigh_mp.json"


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


def form_matrix(x, N):
    xm = mp.mpf(x)
    L = mp.log(xm)
    a = L / 2
    K0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    tail = mp.quad(rho_mp, [L, mp.inf])
    Gd = [2 * a if j == 0 else a for j in range(N)]
    P = [(-1) ** j * mp.sinh(a / 2) / ((j * mp.pi / a) ** 2 + mp.mpf(1) / 4) for j in range(N)]
    pts = [L * mp.mpf(k) / 32 for k in range(33)]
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
    return Q, Gd, a


def c_s(s):
    m2 = mp.quad(lambda v: v ** 2 * mp.exp(-mp.pi * v * v / (s * s)), [-mp.inf, mp.inf])
    m4 = mp.quad(lambda v: v ** 4 * mp.exp(-mp.pi * v * v / (s * s)), [-mp.inf, mp.inf])
    return m4 / m2


def E_even(s, a, nmax=200):
    c = c_s(s)
    def f(v):
        return v * v * (v * v - c) * mp.exp(-mp.pi * v * v / (s * s))
    def g(w):
        ew = mp.exp(w)
        tot = mp.mpf(0)
        for n in range(1, nmax + 1):
            arg = n * ew
            if arg > 12 * s:
                break
            tot += f(arg)
        return mp.exp(w / 2) * tot
    return lambda w: (g(w) + g(-w)) / 2


def cosine_coeffs(func, a, N):
    return [mp.quad(lambda w: func(w) * mp.cos(j * mp.pi * w / a), [-a, 0, a]) for j in range(N)]


def restricted_min(Q, Gd, coeff_vectors):
    """smallest generalized eigenvalue of Q restricted to span(coeff vectors), Gram = diag(Gd)."""
    k = len(coeff_vectors)
    N = len(Gd)
    Qs = mp.matrix(k, k)
    Gs = mp.matrix(k, k)
    for p in range(k):
        for q in range(k):
            Qs[p, q] = sum(coeff_vectors[p][i] * Q[i, j] * coeff_vectors[q][j] for i in range(N) for j in range(N))
            Gs[p, q] = sum(coeff_vectors[p][i] * Gd[i] * coeff_vectors[q][i] for i in range(N))
    # Cholesky of Gs, then symmetric eigenproblem
    Lc = mp.cholesky(Gs)
    Li = mp.inverse(Lc)
    Ms = Li * Qs * Li.T
    Ms = (Ms + Ms.T) / 2
    E = sorted(mp.eigsy(Ms, eigvals_only=True))
    return float(E[0])


if __name__ == "__main__":
    mp.mp.dps = 40
    t0 = time.time()
    N = 28
    rows = []
    for x in (4.0, 5.0, 6.0):
        Q, Gd, a = form_matrix(x, N)
        D = mp.diag([1 / mp.sqrt(Gd[j]) for j in range(N)])
        M = D * Q * D
        lam_full = float(sorted(mp.eigsy(M, eigvals_only=True))[0])
        emaps = []
        for s in (mp.mpf("0.5"), mp.mpf(1), mp.mpf(2)):
            cf = cosine_coeffs(E_even(s, a), a, N)
            emaps.append([cf[j] / Gd[j] for j in range(N)])
        bumps = []
        for frac in (mp.mpf(1), mp.mpf("0.8"), mp.mpf("0.6")):
            b = frac * a
            fn = lambda w, b=b: (mp.cos(mp.pi * w / (2 * b)) ** 4 if abs(w) < b else mp.mpf(0))
            cf = cosine_coeffs(fn, a, N)
            bumps.append([cf[j] / Gd[j] for j in range(N)])
        lam_E = restricted_min(Q, Gd, emaps)
        lam_B = restricted_min(Q, Gd, bumps)
        lam_E1 = [restricted_min(Q, Gd, [v]) for v in emaps]
        row = dict(x=x, lam_full=lam_full, lam_Espan3=lam_E, lam_bumpspan3=lam_B,
                   lam_E_single=lam_E1, ratio_E=lam_E / lam_full, ratio_B=lam_B / lam_full,
                   elapsed_s=time.time() - t0)
        rows.append(row)
        print(json.dumps(row, default=float), flush=True)
        with open(OUT, "w") as f:
            json.dump(dict(rows=rows), f, indent=1, default=float)
