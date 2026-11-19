"""shell_spectrum (quick test, not registered; a copy of shell_coupling.py that prints the whole top of the coupling spectrum,
Tom: "Yes, the step"): the cross term of the shell split, the open input CrossBound n of the sealed
RH.Connections.WidenShell.posAt_succ_iff_crossBound_of_shell, measured on piecewise-polynomial windows.

Interior: even P_{2j}(w/r) on |w| <= r = log(n)/2 (level-n windows). Shell: even P_k((2|w| - r - R)/(R - r)) on
r <= |w| <= R = log(n+1)/2 (disjoint from the interior; the Lean shell starts at log(n - 1/2)/2 and its overlap with the
interior only adds pairs a = phi, e = -phi of ratio exactly 1). Both pieces pole-free separately, as in CrossBound.
The form (weilForm n, pole term dropped, primes m <= n), for even g, h with f(u) = int g(w) h(w + u) dw:
  A(g, h) = k(0) f(0) + int_0^inf rho(u) (f(0) - f(u)) du - 2 sum_{m <= n} Lambda(m) m^{-1/2} f(log m),
  rho(u) = 2 e^{-u/2} / (1 - e^{-2u}),  k(0) = psi(1/4) - log pi
(the sealed Levy form; equal to widen_budget's archimedean formula, checked against its matrices below).
Measured: rho_n^2 = sup B(a, e)^2 / (W(a) W(e)) = lambda_max(W_a^{-1/2} B W_e^{-1} B^T W_a^{-1/2}); CrossBound needs <= 1.
Interior block and pole vector at full precision from widen_budget.level(n) (exact cache); shell and cross blocks by
composite Gauss quadrature exact for the polynomial pieces (floats).
Usage (repo root): sage -python shell_coupling.py <cache.json> <n> <Ni> <Ns> [dps]
"""
import sys, os, time
import numpy as np
from fractions import Fraction
from scipy.special import eval_legendre
import mpmath as mp

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *[".."] * 5))
sys.path.insert(0, os.path.join(ROOT, "compute", "sage", "widen_budget"))
import widen_budget as wb

def mangoldt(m):
    return wb.mangoldt(m)

def run(cache, n, Ni, Ns, dps=60):
    t0 = time.time()
    r, R = np.log(n) / 2, np.log(n + 1) / 2
    NB = Ni + Ns
    gx, gw = np.polynomial.legendre.leggauss(120)
    ux, uw = np.polynomial.legendre.leggauss(200)

    def basis(x):
        x = np.asarray(x, dtype=float)
        out = np.zeros((NB, x.size))
        ax = np.abs(x)
        mi = ax <= r
        for j in range(Ni):
            out[j, mi] = eval_legendre(2 * j, x[mi] / r)
        ms = (ax >= r) & (ax <= R)
        s = (2 * ax[ms] - r - R) / (R - r)
        for k in range(Ns):
            out[Ni + k, ms] = eval_legendre(k, s)
        return out

    def gauss_on(bps):
        bps = np.unique(np.asarray(bps, dtype=float))
        xs, ws = [], []
        for lo, hi in zip(bps[:-1], bps[1:]):
            if hi - lo < 1e-15: continue
            xs.append((hi - lo) / 2 * gx + (hi + lo) / 2); ws.append((hi - lo) / 2 * gw)
        return np.concatenate(xs), np.concatenate(ws)

    def Fmat(u):
        lo, hi = -R, R - u
        if hi <= lo: return np.zeros((NB, NB))
        pts = [p for p in (-R, -r, r, R, -R - u, -r - u, r - u, R - u) if lo <= p <= hi] + [lo, hi]
        x, w = gauss_on(pts)
        P, Q = basis(x), basis(x + u)
        F = (P * w) @ Q.T
        return (F + F.T) / 2

    k0 = float(mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi))
    rho = lambda u: 2 * np.exp(-u / 2) / (-np.expm1(-2 * u))
    tail = sum(2 * np.exp(-(2 * j + 0.5) * 2 * R) / (2 * j + 0.5) for j in range(200))
    F0 = Fmat(0.0)
    A = (k0 + tail) * F0
    ubp = sorted(set([0.0, R - r, 2 * r, R + r, 2 * R]))
    for lo, hi in zip(ubp[:-1], ubp[1:]):
        for xq, wq in zip(ux, uw):
            u = (hi - lo) / 2 * xq + (hi + lo) / 2
            A += (hi - lo) / 2 * wq * rho(u) * (F0 - Fmat(u))
    primes = [m for m in range(2, n + 1) if mangoldt(m)]
    for m in primes:
        A -= 2 * np.log(mangoldt(m)) / np.sqrt(m) * Fmat(np.log(m))
    xp, wp = gauss_on([-R, -r, r, R])
    cvec = (basis(xp) * wp) @ np.cosh(xp / 2)
    t_float = time.time() - t0

    # interior at full precision (widen_budget, exact autocorrelation cache)
    mp.mp.dps = dps
    data = wb._load(cache, mp, Ni)
    nodes = wb.gl_nodes(mp, 300)
    L = wb.level(mp, data, nodes, n, Ni, mp.mpf(1))
    Aint = L["Ar"] + wb.msum(mp, Ni, L["Pr"].values())
    Gint, cint = L["G"], L["c"]
    chk_A = max(abs(float(Aint[i, j]) - A[i, j]) for i in range(Ni) for j in range(Ni))
    chk_G = max(abs(float(Gint[i, j]) - F0[i, j]) for i in range(Ni) for j in range(Ni))
    chk_c = max(abs(float(cint[i]) - cvec[i]) for i in range(Ni))

    # orthonormal coordinates (both Gram blocks diagonal; cross Gram zero)
    d = np.sqrt(np.diag(F0)); offG = np.max(np.abs(F0 - np.diag(np.diag(F0))))
    An = A / np.outer(d, d); cn = cvec / d
    def perp(c):
        k = len(c); Z, _ = np.linalg.qr(np.column_stack([c, np.eye(k)])); return Z[:, 1:k]
    Za, Ze = perp(cn[:Ni]), perp(cn[Ni:])
    # full-precision interior, projected
    dm = [1 / mp.sqrt(Gint[i, i]) for i in range(Ni)]
    Am = mp.matrix(Ni, Ni)
    for i in range(Ni):
        for j in range(Ni): Am[i, j] = Aint[i, j] * dm[i] * dm[j]
    cm = mp.matrix([cint[i] * dm[i] for i in range(Ni)])
    # Gram-Schmidt complement of cm in mp
    Zc = []
    for k in range(Ni):
        v = mp.matrix([1 if i == k else 0 for i in range(Ni)])
        for wv in [cm / mp.norm(cm)] + Zc: v = v - (wv.T * v)[0] * wv
        if mp.norm(v) > mp.mpf(10) ** (-dps // 3) and len(Zc) < Ni - 1: Zc.append(v / mp.norm(v))
    Zam = mp.matrix(Ni, Ni - 1)
    for k, v in enumerate(Zc):
        for i in range(Ni): Zam[i, k] = v[i]
    Wa = Zam.T * Am * Zam
    Za_f = np.array([[float(Zam[i, k]) for k in range(Ni - 1)] for i in range(Ni)])
    We = Ze.T @ An[Ni:, Ni:] @ Ze
    Bc = Za_f.T @ An[:Ni, Ni:] @ Ze
    lam_a = min(mp.eigsy(Wa, eigvals_only=True))
    lam_e = float(np.linalg.eigvalsh(We)[0])
    # rho^2 = lambda_max(Wa^{-1/2} Bc We^{-1} Bc^T Wa^{-1/2}) in mp
    E, U = mp.eigsy(Wa)
    Wah = U * mp.diag([1 / mp.sqrt(E[i]) for i in range(len(E))]) * U.T
    Mf = Bc @ np.linalg.solve(We, Bc.T)
    Mm = mp.matrix(Mf.tolist())
    S = Wah * Mm * Wah
    S = (S + S.T) / 2
    ev = sorted(mp.eigsy(S, eigvals_only=True))
    rho2 = ev[-1]
    # share of the interior ground direction: beta0^2 / lambda0 against rho^2
    i0 = min(range(len(E)), key=lambda i: E[i])
    u0 = U[:, i0]
    g0 = (u0.T * Mm * u0)[0] / E[i0]
    # float check of the whole split: interior float block
    Wa_f = Za.T @ An[:Ni, :Ni] @ Za
    lam_a_float = float(np.linalg.eigvalsh(Wa_f)[0])
    # joint form on the direct sum, one pole constraint (should approach lambda(n + 1))
    Zj = perp(cn)
    lam_joint = float(np.linalg.eigvalsh(Zj.T @ An @ Zj)[0])
    print(f"n={n} Ni={Ni} Ns={Ns} dps={dps}: r={r:.6f} R={R:.6f} primes {primes}")
    print(f"  checks vs widen_budget interior: |A| {chk_A:.1e}, |G| {chk_G:.1e}, |c| {chk_c:.1e}; cross Gram {offG:.1e}")
    print(f"  interior pole-free min (mp) {mp.nstr(lam_a, 8)}  (float {lam_a_float:.6e});  shell pole-free min {lam_e:.6f}")
    print(f"  joint split, one pole constraint: min {lam_joint:.6e}")
    print(f"  rho^2 = {mp.nstr(rho2, 15)}   1 - rho^2 = {mp.nstr(1 - rho2, 6)}   next {mp.nstr(ev[-2], 6)}")
    print("  top of the coupling spectrum, 1 - rho_j^2:", " ".join(mp.nstr(1 - ev[-j], 4) for j in range(1, 9)), flush=True)
    print(f"  ground direction alone: beta0^2/(lambda0) over We = {mp.nstr(g0, 15)}  (1 - that = {mp.nstr(1 - g0, 6)})")
    print(f"  wall {time.time() - t0:.0f}s (float part {t_float:.0f}s)", flush=True)

if __name__ == "__main__":
    a = sys.argv
    run(a[1], int(a[2]), int(a[3]), int(a[4]), int(a[5]) if len(a) > 5 else 60)
