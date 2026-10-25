"""
263_emap_radical_test.sage (2026-09-01)

(A) Connes' E-map images as null vectors of the (general, non-even) Weil form.
    f_k(v) = v^{2k} (v^2 - c_k) exp(-pi v^2 / s^2), c_k chosen so that
    int f_k = 0 (f_k(0) = 0 automatically for k >= 1). In log coordinates
    g(w) = e^{alpha w} sum_{n>=1} f(n e^w), alpha in {1/2, 0, -1/2} tried.
    General form: W(g) = 2 M(-1/2) M(+1/2) + arch(g) - 2 sum_{n<=x} Lambda(n)/sqrt(n) A_g(log n),
    M(c) = int g e^{c w}, arch via (255): k(0)||g||^2 + int rho(u)(||g||^2 - A_g(u)) du.
    Reports W and the three terms, per (k, s, alpha).
(B) Compression: the top near-null vectors v_1, v_2 of the level-x form (cosine
    basis N=28, mpmath 40 digits) at x in {4, 5, 6} projected (least squares in
    L^2 of the window) onto the span of the EVEN PARTS of E(f_k)|_window over
    k = 1..8, s in {0.5, 1, 2}; residual norm fraction. Control: raised cosine.
Receipt: _out/263_emap_radical_test.json
"""
import json, os, time
import numpy as np
import mpmath as mp
from numpy.polynomial.legendre import leggauss
from math import factorial

os.makedirs("_out", exist_ok=True)
OUT = "_out/263_emap_radical_test.json"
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


def rho_np(u):
    return 2.0 * np.exp(-u / 2.0) / (-np.expm1(-2.0 * u))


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


# ---------- test functions f_k and the E-map ----------

def gauss_moment(m, s):
    """int v^{2m} exp(-pi v^2/s^2) dv = s^{2m+1} (2m)!/(m! 4^m) pi^{-m} ... exact."""
    return float(mp.quad(lambda v: v ** (2 * m) * mp.exp(-mp.pi * v * v / (s * s)), [-mp.inf, mp.inf]))


def f_k(k, s):
    c = gauss_moment(k + 1, s) / gauss_moment(k, s)      # int f = 0
    def f(v):
        v = np.asarray(v, dtype=float)
        return v ** (2 * k) * (v * v - c) * np.exp(-np.pi * v * v / (s * s))
    return f, c


def E_log(f, w, alpha, nmax=400):
    """g(w) = e^{alpha w} sum_{n=1}^{nmax} f(n e^w)."""
    w = np.asarray(w, dtype=float)
    ew = np.exp(w)
    tot = np.zeros_like(w)
    for n in range(1, nmax + 1):
        tot += f(n * ew)
    return np.exp(alpha * w) * tot


# ---------- the general Weil form on a grid ----------

WLO, WHI, NW = -4.0, 4.0, 16001
WGRID = np.linspace(WLO, WHI, NW)
DW = WGRID[1] - WGRID[0]


def autocorr_grid(g, u):
    """A_g(u) = int g(w) g(w+u) dw on the uniform grid (shift by interpolation)."""
    gs = np.interp(WGRID + u, WGRID, g, left=0.0, right=0.0)
    return float(np.sum(g * gs) * DW)


UGL = 400
_us, _uw = leggauss(UGL)
_us = 0.5 * (_us + 1.0)
_uw = 0.5 * _uw


def weil_general(g, xcomb=None):
    norm2 = float(np.sum(g * g) * DW)
    # effective support diameter
    nz = np.where(np.abs(g) > 1e-14 * np.max(np.abs(g)))[0]
    Ld = WGRID[nz[-1]] - WGRID[nz[0]]
    Mm = float(np.sum(g * np.exp(-0.5 * WGRID)) * DW)
    Mp = float(np.sum(g * np.exp(0.5 * WGRID)) * DW)
    pole = 2 * Mm * Mp
    u = Ld * _us ** 2
    wu = _uw * 2 * Ld * _us
    energy = 0.0
    for uk, wk in zip(u, wu):
        energy += wk * rho_np(uk) * (norm2 - autocorr_grid(g, uk))
    arch = K0f * norm2 + energy + norm2 * rho_tail(Ld)
    x = xcomb if xcomb is not None else float(np.exp(Ld))
    comb = 0.0
    for n in range(2, int(np.floor(x)) + 1):
        lam = vonMangoldt(n)
        if lam == 0.0:
            continue
        comb += 2 * lam / np.sqrt(n) * autocorr_grid(g, float(np.log(n)))
    return dict(W=pole + arch - comb, pole=pole, arch=arch, comb=comb, norm2=norm2,
                support_diam=Ld, comb_x=x, rel=(pole + arch - comb) / (abs(pole) + abs(arch) + abs(comb)))


# ---------- part B: minimizers (261b machinery) ----------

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


def minimizers_mp(x, N=28, dps=40, nvec=3):
    mp.mp.dps = dps
    xm = mp.mpf(x)
    L = mp.log(xm)
    a = L / 2
    K0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    tail = mp.quad(rho_mp, [L, mp.inf])
    Gd = [2 * a if j == 0 else a for j in range(N)]
    P = [(-1) ** j * mp.sinh(a / 2) / ((j * mp.pi / a) ** 2 + mp.mpf(1) / 4) for j in range(N)]
    pts = [L * mp.mpf(k) / 16 for k in range(17)]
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
    E, V = mp.eigsy(M)
    idx = sorted(range(N), key=lambda k: E[k])
    vecs = []
    for r in range(nvec):
        v = np.array([float(V[i, idx[r]]) for i in range(N)])
        vecs.append((float(E[idx[r]]), v / np.sqrt(np.array([float(g) for g in Gd]))))
    mp.mp.dps = 20
    return float(a), vecs


def cos_window_on_grid(coeffs, a, w):
    g = np.zeros_like(w)
    mask = np.abs(w) < a
    for j in range(len(coeffs)):
        g[mask] += coeffs[j] * np.cos(j * np.pi * w[mask] / a)
    return g


def projection_residual(target, basis_funcs, w, dw):
    """Least-squares residual fraction of target in span(basis) on the grid."""
    Bm = np.stack(basis_funcs, axis=1)
    G = Bm.T @ Bm * dw
    b = Bm.T @ target * dw
    # regularized solve (basis may be near-dependent)
    coef = np.linalg.lstsq(G, b, rcond=1e-14)[0]
    fit = Bm @ coef
    return float(np.sqrt(np.sum((target - fit) ** 2) * dw / (np.sum(target ** 2) * dw)))


if __name__ == "__main__":
    t0 = time.time()
    # ---- (A) radical test ----
    resA = []
    for k in (1, 2):
        for s in (1.0, 0.7):
            f, c = f_k(k, s)
            for alpha in (0.5, 0.0, -0.5):
                g = E_log(f, WGRID, alpha)
                r = weil_general(g)
                r.update(dict(k=k, s=s, alpha=alpha, c=c, gmax=float(np.max(np.abs(g)))))
                resA.append(r)
                print(json.dumps(dict(k=k, s=s, alpha=alpha, W=r["W"], rel=r["rel"], pole=r["pole"],
                                      arch=r["arch"], comb=r["comb"], diam=r["support_diam"]), default=float), flush=True)
    out["A_radical"] = resA
    save()
    # sanity: an ordinary window is NOT null
    a0 = 0.8
    gctrl = np.where(np.abs(WGRID) < a0, np.cos(np.pi * WGRID / (2 * a0)) ** 4, 0.0)
    rc = weil_general(gctrl)
    out["A_control_raised_cosine"] = rc
    print("control:", json.dumps(dict(W=rc["W"], rel=rc["rel"]), default=float), flush=True)
    save()

    # ---- (B) compression ----
    resB = []
    best_alpha = min(resA, key=lambda r: abs(r["rel"]))["alpha"]
    out["B_alpha_used"] = best_alpha
    for x in (4.0, 5.0, 6.0):
        a, vecs = minimizers_mp(x)
        w = WGRID[np.abs(WGRID) < a]
        dw = DW
        basis = []
        labels = []
        for k in range(1, 9):
            for s in (0.5, 1.0, 2.0):
                f, c = f_k(k, s)
                g = E_log(f, w, best_alpha)
                gm = E_log(f, -w, best_alpha)
                ge = 0.5 * (g + gm)                      # even part on the window
                if np.max(np.abs(ge)) > 0:
                    basis.append(ge / np.sqrt(np.sum(ge ** 2) * dw))
                    labels.append((k, s))
        row = dict(x=x, a=a, n_basis=len(basis), residuals=[])
        for r, (lam, coeffs) in enumerate(vecs):
            vg = cos_window_on_grid(coeffs, a, w)
            res = projection_residual(vg, basis, w, dw)
            row["residuals"].append(dict(mode=r + 1, lam=lam, residual=res))
        ctrl = np.cos(np.pi * w / (2 * a)) ** 4
        row["control_residual"] = projection_residual(ctrl, basis, w, dw)
        row["elapsed_s"] = time.time() - t0
        resB.append(row)
        out["B_compression"] = resB
        save()
        print(json.dumps(row, default=float), flush=True)
    out["elapsed_s"] = time.time() - t0
    save()
