"""far_need (quick test, not a receipt; Tom: "look at what the far floor bound would need").

The band reduction uses its far floor only as `mu <= m_x(tau)` on `(T, oo)` (`collapsedMultiplier_ge_farFloor` inside
`weilForm_ge_headForm`), `m_x = k - 2 D_x`, `D_x(tau) = sum_{2<=n<=x} Lambda(n) n^(-1/2) cos(tau log n)`,
`k(tau) = Re psi(1/4 + i tau/2) - log pi`.  The thesis takes `mu = k(T) - 2 S(x)`.  Measured here:

 1. the sharpest pointwise floor, `inf_{tau > T} m_x(tau)`, and with the photon at its natural weight 2
    (`m_x + 2 photonK(log x)`, which equals `m_x` against every pole-free window): the last `tau` where each is negative,
    `T*(x)`, against the thesis's `T_min(x)` (scan of `[0, T_min(x)]`, beyond which `m_x >= 0` by the thesis's bound);
 2. at fixed `T = 70`: `inf` over `[70, 470]` of both as `x` grows;
 3. the reading: `m_x + 2 photonK = 2 sum_rho sin((gamma - tau) log x)/(gamma - tau) + 2 Re[x^(-1/2+i tau)/(-1/2+i tau)]`
    (explicit formula, with `Re zeta'/zeta(1/2 + i tau) = -k(tau)/2`), checked with the first zeros.
Floats.  Usage (repo root): sage -python intake/raw/plans_2026-11-18/band_level_four/scratch/far_need.py
"""
import math, sys
import numpy as np
from scipy.special import psi
from scipy.optimize import minimize_scalar
import mpmath as mp


def vm(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return math.log(p) if m == 1 else 0.0
    return 0.0


def teeth(x):
    ns = [n for n in range(2, int(math.floor(x)) + 1) if vm(n) > 0]
    return np.array([math.log(n) for n in ns]), np.array([vm(n) / math.sqrt(n) for n in ns])


def k(tau):
    return psi(0.25 + 0.5j * np.asarray(tau, dtype=float)).real - math.log(math.pi)


def photonK(L, tau):
    tau = np.asarray(tau, dtype=float)
    out = 0.0
    for a in (0.5, -0.5):
        z = a + 1j * tau
        out = out + ((np.exp(z * L) - 1) / z).real
    return out


def m(x, tau, photon=0.0):
    lg, w = teeth(x)
    tau = np.asarray(tau, dtype=float)
    D = np.cos(np.outer(tau, lg)) @ w
    return k(tau) - 2 * D + photon * photonK(math.log(x), tau)


def T_min(x):
    S = teeth(x)[1].sum()
    return float(mp.findroot(lambda T: mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * T / 2)) - mp.log(mp.pi) - 2 * S,
                             2 * mp.pi * mp.e ** (2 * S)))


def scan(x, lo, hi, photon, h=0.02, chunk=2_000_000, thr=0.15):
    """inf of m on [lo, hi] and the last tau where m < 0, by a grid of step h refined at the low local minima."""
    best, best_t, last_neg = np.inf, None, None
    t0 = lo
    while t0 < hi:
        t = np.arange(t0, min(hi, t0 + chunk * h), h)
        v = m(x, t, photon)
        i = np.argmin(v)
        if v[i] < best:
            best, best_t = float(v[i]), float(t[i])
        idx = np.where((v[1:-1] <= v[:-2]) & (v[1:-1] <= v[2:]) & (v[1:-1] < thr))[0] + 1
        for j in idx:
            r = minimize_scalar(lambda s: float(m(x, [s], photon)[0]), bounds=(t[j] - h, t[j] + h), method="bounded",
                                options={"xatol": 1e-9})
            if r.fun < best:
                best, best_t = float(r.fun), float(r.x)
            if r.fun < 0:
                last_neg = float(r.x) if last_neg is None else max(last_neg, float(r.x))
        t0 += chunk * h
    return best, best_t, last_neg


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    if part in ("1", "all"):
        print("## 1. sharpest pointwise far floor, per level")
        print("| x | T_min (thesis) | T* (m_x) | inf_{tau>70} m_x | T* (m_x + 2 photon) | inf_{tau>70} (m_x + 2 photon) |")
        for x in (3.5, 4, 5, 6, 7, 8, 10, 12, 16, 20):
            Tm = T_min(x)
            h = 0.02 if Tm < 2e5 else 0.04
            b0, _, n0 = scan(x, 0.0, Tm, 0.0, h)
            b2, _, n2 = scan(x, 0.0, Tm, 2.0, h)
            c0 = scan(x, 70.0, Tm, 0.0, h)[0]
            c2 = scan(x, 70.0, Tm, 2.0, h)[0]
            f = lambda v: "none" if v is None else f"{v:.2f}"
            print(f"| {x} | {Tm:.4g} | {f(n0)} | {c0:.4f} | {f(n2)} | {c2:.4f} |", flush=True)
    if part in ("2", "all"):
        print("## 2. fixed T = 70: inf over [70, 470] as the level grows")
        print("| x | log x | inf m_x | inf (m_x + 2 photon) | 2 sqrt(x)/70 |")
        for x in (4, 8, 16, 32, 64, 128, 256, 512, 1024, 4096, 16384):
            b0 = scan(x, 70.0, 470.0, 0.0, 0.005, thr=10.0)[0]
            b2 = scan(x, 70.0, 470.0, 2.0, 0.005, thr=10.0)[0]
            print(f"| {x} | {math.log(x):.3f} | {b0:.4f} | {b2:.4f} | {2 * math.sqrt(x) / 70:.4f} |", flush=True)
    if part in ("3", "all"):
        print("## 3. the zeros' reading at x = 10 and x = 100")
        N = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
        gam = np.array([float(mp.im(mp.zetazero(j))) for j in range(1, N + 1)])
        print(f"zeros: {N}, up to height {gam[-1]:.1f}")
        for x in (10.0, 100.0):
            L = math.log(x)
            tau = np.arange(20.0, 120.0, 0.05)
            lhs = m(x, tau, 2.0)
            u1, u2 = gam[None, :] - tau[:, None], gam[None, :] + tau[:, None]
            Z = 2 * (np.sin(u1 * L) / u1 + np.sin(u2 * L) / u2).sum(axis=1)
            z = -0.5 + 1j * tau
            rhs = Z + 2 * (np.exp(z * L) / z).real
            d = lhs - rhs
            print(f"x = {x}: max |m_x + 2 photon - zero sum| on [20, 120] = {np.abs(d).max():.4f} "
                  f"(range of m_x + 2 photon: {lhs.min():.3f} .. {lhs.max():.3f})")
