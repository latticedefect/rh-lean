"""
256_certified_tail_feasibility.sage (2026-09-01)

Feasibility of a finite certified close of Stability at level x, in the
w-space form of 255:
  weilForm(x,g) = 2 M0(g)^2 + E_x(g) + (k(0) - 2 S_x) ||g||^2,
  E_x(g) = int_0^inf rho(u)(||g||^2 - A_g(u)) du + 2 sum_{n<=x} Lambda(n)/sqrt(n) (||g||^2 - A_g(log n)).
Basis: Dirichlet even cosines phi_j(w) = cos((2j+1) pi w / (2a)) on [-a,a],
a = log(x)/2 (orthogonal, G_jj = a, vanishing at +-a). All matrix entries
closed-form in the shift + Gauss-Legendre in u = L s^2. Normalized matrix
M = Q / a. Reports: diagonal growth, off-diagonal decay exponent, Gershgorin
row margins and the first index past which they stay positive, block-Schur
certificates for block sizes B, the truncated lambda_min, and the estimated
beyond-N remainder. Receipt: _out/256_certified_tail_feasibility.json
"""
import json, os, time
import numpy as np
import mpmath as mp
from numpy.polynomial.legendre import leggauss

os.makedirs("_out", exist_ok=True)
OUT = "_out/256_certified_tail_feasibility.json"
out = {}


def save():
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=float)


mp.mp.dps = 20
K0f = float(mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi))


def rho_mp(u):
    u = mp.mpf(u)
    return 2 * mp.exp(-u / 2) / (1 - mp.exp(-2 * u))


def rho_tail(L):
    return float(mp.quad(rho_mp, [mp.mpf(L), mp.inf]))


def archKernel(tau):
    return float(mp.re(mp.digamma(mp.mpc(mp.mpf(1) / 4, mp.mpf(tau) / 2))) - mp.log(mp.pi))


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


NGL = 8000
_s, _ws = leggauss(NGL)
_s = 0.5 * (_s + 1.0)
_ws = 0.5 * _ws


def rho_np(u):
    return 2.0 * np.exp(-u / 2.0) / (-np.expm1(-2.0 * u))


def alpha(j, a):
    return (2 * j + 1) * np.pi / (2 * a)


def A_ij_np(i, j, u, a):
    """int_{-a}^{a-u} cos(al_i w) cos(al_j (w+u)) dw, vectorized in u."""
    al = alpha(i, a)
    be = alpha(j, a)
    lo = -a
    hi = a - u
    s = al + be
    I1 = (np.sin(s * hi + be * u) - np.sin(s * lo + be * u)) / s
    if i == j:
        I2 = (hi - lo) * np.cos(be * u)
    else:
        d = al - be
        I2 = (np.sin(d * hi - be * u) - np.sin(d * lo - be * u)) / d
    return 0.5 * (I1 + I2)


def pole_vec(N, a):
    return np.array([2 * (-1) ** j * alpha(j, a) * np.cosh(a / 2) / (alpha(j, a) ** 2 + 0.25)
                     for j in range(N)])


def build_M(x, N):
    x = float(x)
    N = int(N)
    L = float(np.log(x))
    a = L / 2
    u = L * _s ** 2
    wu = _ws * 2 * L * _s
    r = rho_np(u) * wu
    tail = rho_tail(L)
    ns = [n for n in range(2, int(np.floor(x)) + 1) if vonMangoldt(n) > 0]
    wts = {n: vonMangoldt(n) / np.sqrt(n) for n in ns}
    Sx = sum(wts.values())
    logs = {n: float(np.log(n)) for n in ns}
    P = pole_vec(N, a)
    Q = np.zeros((N, N))
    for i in range(N):
        for j in range(i, N):
            gij = a if i == j else 0.0
            e = np.sum(r * (gij - A_ij_np(i, j, u, a))) + gij * tail
            c = 0.0
            for n in ns:
                t = logs[n]
                if t >= 2 * a:
                    c += 2 * wts[n] * gij
                else:
                    c += 2 * wts[n] * (gij - A_ij_np(i, j, np.array([t]), a)[0])
            Q[i, j] = Q[j, i] = 2 * P[i] * P[j] + e + c + (K0f - 2 * Sx) * gij
    return Q / a, dict(x=x, L=L, a=a, N=N, S_x=Sx, kappa=2 * Sx - K0f, tail=tail)


def analyze(x, N, blocks=(10, 20, 30, 40, 60, 80)):
    M, meta = build_M(x, N)
    a = meta["a"]
    diag = np.diag(M).copy()
    absM = np.abs(M)
    np.fill_diagonal(absM, 0.0)
    rowsum = absM.sum(axis=1)
    margin = diag - rowsum
    # first j0 with margin_j > 0 for all j >= j0 (within N)
    j0 = None
    for j in range(N):
        if np.all(margin[j:] > 0):
            j0 = j
            break
    # off-diagonal decay exponent: fit |M_ij| ~ C |i-j|^-p along rows i in {0,5,20,50}
    fits = {}
    for i in [0, 5, 20, 50]:
        if i >= N:
            continue
        js = np.arange(i + 5, N)
        vals = np.abs(M[i, js])
        mask = vals > 0
        if mask.sum() > 10:
            sl, ic = np.polyfit(np.log(js[mask] - i), np.log(vals[mask]), 1)
            fits[str(i)] = dict(exponent=float(-sl), C=float(np.exp(ic)))
    # symbol prediction for the diagonal: k(alpha_j) - 2 S_x + 2 P_j^2/a
    symb = [archKernel(alpha(j, a)) - 2 * meta["S_x"] for j in [0, 1, 2, 5, 10, 20, 50, 100, N - 1] if j < N]
    ev = np.linalg.eigvalsh(0.5 * (M + M.T))
    lam_min_trunc = float(ev[0])
    certs = []
    for B in blocks:
        if B >= N:
            continue
        MBB = M[:B, :B]
        MBt = M[:B, B:]
        lamB = float(np.linalg.eigvalsh(0.5 * (MBB + MBB.T))[0])
        tB = float(np.min(margin[B:]))
        coupling = float(np.linalg.norm(MBt, 2))
        schur_ok = None
        lam_schur = None
        if tB > 0:
            S = MBB - MBt @ MBt.T / tB
            lam_schur = float(np.linalg.eigvalsh(0.5 * (S + S.T))[0])
            schur_ok = bool(lam_schur > 0)
        certs.append(dict(B=B, lam_block=lamB, tail_gershgorin_min=tB, coupling_norm=coupling,
                          lam_schur=lam_schur, certified_positive=schur_ok))
    # beyond-N remainder estimate from the fitted decay: sum_{i>N} C |i-j|^-p for j <= N/2
    rem = None
    if "20" in fits:
        p = fits["20"]["exponent"]
        C = fits["20"]["C"]
        rem = float(C * sum((N - N // 2 + k) ** (-p) for k in range(1, 20000)))
    return dict(meta=meta, diag_sample=[float(diag[j]) for j in [0, 1, 2, 5, 10, 20, 50, 100, N - 1] if j < N],
                symbol_sample=symb, rowsum_sample=[float(rowsum[j]) for j in [0, 1, 2, 5, 10, 20, 50, 100, N - 1] if j < N],
                margin_sample=[float(margin[j]) for j in [0, 1, 2, 5, 10, 20, 50, 100, N - 1] if j < N],
                first_index_all_margins_positive=j0, offdiag_decay_fits=fits,
                lam_min_truncated=lam_min_trunc, certificates=certs,
                beyond_N_remainder_estimate=rem)


if __name__ == "__main__":
    t0 = time.time()
    out["constants"] = dict(k0=K0f, n_gl=NGL)
    res = []
    for x in [2.0, 2.2, 2.5, 3.0, 1.5]:
        r = analyze(x, 200)
        r["elapsed_s"] = time.time() - t0
        res.append(r)
        out["analysis"] = res
        save()
        print(json.dumps(dict(x=x, j0=r["first_index_all_margins_positive"], lam_min=r["lam_min_truncated"],
                              fits=r["offdiag_decay_fits"], certs=r["certificates"],
                              rem=r["beyond_N_remainder_estimate"]), default=float))
    out["elapsed_s"] = time.time() - t0
    save()
