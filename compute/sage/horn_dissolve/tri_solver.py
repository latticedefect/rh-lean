"""horn_dissolve: eigenvalues of the hyperbolic (2,3,n) orbifold = Neumann U Dirichlet spectra of the triangle (pi/n, pi/2, pi/3).
Method of particular solutions (Betcke-Trefethen subspace angle) with the polar expansion about ONE vertex V of order m:
    u = sum_k a_k f_{mk}(rho) cos(mk theta)  (N)   or  sin(mk theta)  (D),
    f_mu regular at 0:  f_ss = (mu^2 - lambda sinh^2 rho) f,  s = log tanh(rho/2)   (conformal coordinate).
The boundary condition is imposed on the side opposite V.  Run with `sage -python` (numpy/scipy).
Registered: compute/receipts/2026-11-03_horn_dissolve/proposal.md.
"""
import math, sys, time, json
import numpy as np
from scipy.integrate import solve_ivp
from numpy.polynomial.legendre import leggauss

PI = math.pi


def sh2(s):
    e2 = np.exp(2.0 * s)
    return 4.0 * e2 / (1.0 - e2) ** 2


def radial(lams, mu, s_pts, interval=0.25):
    """Regular solution F(s), F_s(s) of F_ss = (mu^2 - lam sinh^2 rho) F at the points s_pts (all < 0), vectorised over lams.
    Overall constant per (lam, mu) is arbitrary (columns are normalised later) but consistent across s_pts.
    Returns F, G arrays of shape (L, len(s_pts))."""
    lams = np.asarray(lams, float)
    L = len(lams)
    s_pts = np.asarray(s_pts, float)
    smax = float(s_pts.max())
    s0 = max(-7.0, -550.0 / mu) if mu > 0 else -7.0
    x0 = math.exp(2 * s0)
    c1 = -lams / (mu + 1.0)
    c2 = lams * (lams / (mu + 1.0) - 2.0) / (2.0 * (mu + 2.0))
    F0 = 1 + c1 * x0 + c2 * x0 ** 2
    G0 = mu + c1 * (mu + 2.0) * x0 + c2 * (mu + 4.0) * x0 ** 2
    F = np.zeros((L, len(s_pts)))
    G = np.zeros((L, len(s_pts)))
    below = s_pts <= s0
    if below.any():
        sb = s_pts[below]
        xb = np.exp(2 * sb)[None, :]
        ex = np.exp(mu * (sb - s0))[None, :]
        F[:, below] = ex * (1 + c1[:, None] * xb + c2[:, None] * xb ** 2)
        G[:, below] = ex * (mu + c1[:, None] * (mu + 2.0) * xb + c2[:, None] * (mu + 4.0) * xb ** 2)
    if smax <= s0:
        return F, G
    nrm = np.hypot(F0, G0)
    y = np.concatenate([F0 / nrm, G0 / nrm])
    logscale = np.log(nrm)
    e1 = np.arange(s0, min(-3.0, smax), 0.5)
    e2 = np.arange(max(-3.0, s0), smax, interval)
    edges = np.unique(np.concatenate([e1, e2, [smax]]))
    mu2 = float(mu) ** 2

    def rhs(s, yy):
        q = mu2 - lams * sh2(s)
        return np.concatenate([yy[L:], q * yy[:L]])

    for a, b in zip(edges[:-1], edges[1:]):
        sel = np.where((s_pts > a) & (s_pts <= b) & (~below))[0]
        te = list(s_pts[sel])
        need_end = (len(te) == 0) or (te[-1] < b)
        if need_end:
            te.append(b)
        sol = solve_ivp(rhs, (a, b), y, method="DOP853", t_eval=np.array(te), rtol=1e-13, atol=1e-15)
        Y = sol.y  # (2L, len(te))
        sc = np.exp(logscale)[:, None]
        for j, idx in enumerate(sel):
            F[:, idx] = Y[:L, j] * sc[:, 0]
            G[:, idx] = Y[L:, j] * sc[:, 0]
        y = Y[:, -1].copy()
        nrm = np.hypot(y[:L], y[L:])
        y[:L] /= nrm
        y[L:] /= nrm
        logscale = logscale + np.log(nrm)
    return F, G


class Triangle:
    """Triangle with angles pi/n (A), pi/2 (B), pi/3 (C); polar frame at the chosen vertex."""

    def __init__(self, n, vertex="A", angles=None):
        self.n = n
        self.vertex = vertex
        ang = {"A": PI / n, "B": PI / 2, "C": PI / 3} if angles is None else dict(angles)
        self.ang = ang
        self.mord = {"A": n, "B": 2, "C": 3}
        # side opposite each vertex
        opp = {}
        for x in "ABC":
            o = [y for y in "ABC" if y != x]
            a, b, c = ang[x], ang[o[0]], ang[o[1]]
            opp[x] = math.acosh((math.cos(a) + math.cos(b) * math.cos(c)) / (math.sin(b) * math.sin(c)))
        self.opp = opp
        PQ = {"A": ("B", "C"), "B": ("C", "A"), "C": ("A", "B")}
        V = vertex
        P, Q = PQ[V]
        self.m = {"A": n, "B": 2, "C": 3}[V]
        if angles is not None:
            self.m = int(round(PI / ang[V]))
        p = opp[Q]  # |VP|
        q = opp[P]  # |VQ|
        self.zP = math.tanh(p / 2)
        self.zQ = math.tanh(q / 2) * complex(math.cos(PI / self.m), math.sin(PI / self.m))
        wQ = (self.zQ - self.zP) / (1 - self.zP * self.zQ)
        self.dPQ = 2 * math.atanh(abs(wQ))
        self.phi = wQ / abs(wQ)
        self.dcheck = abs(self.dPQ - opp[V])
        self.rhomax = max(p, q)

    def boundary(self, Mb):
        x, w = leggauss(Mb)
        s = (x + 1) * 0.5 * self.dPQ
        wv = np.tanh(s / 2) * self.phi
        zP = self.zP
        z = (wv + zP) / (1 + zP * wv)
        dz = (1 - zP * zP) / (1 + zP * wv) ** 2 * (0.5 / np.cosh(s / 2) ** 2) * self.phi
        T = dz / np.abs(dz)
        Nv = 1j * T
        az = np.abs(z)
        eth = 1j * z / az
        er = z / az
        Nr = (Nv * np.conj(er)).real
        Nt = (Nv * np.conj(eth)).real
        rho = 2 * np.arctanh(az)
        th = np.angle(z)
        return rho, th, Nr, Nt

    def interior(self, Mi, rng):
        rho_b, th_b, _, _ = self.boundary(max(Mi, 64))
        j = rng.integers(0, len(rho_b), Mi)
        t = np.sqrt(rng.random(Mi))
        # shrink along the ray from the vertex (star-shaped); keep away from vertex slightly
        t = 0.02 + 0.98 * t
        return rho_b[j] * t, th_b[j]


class Solver:
    def __init__(self, n, vertex="A", kextra=12.0, mb_fac=2.5, seed=12345, angles=None, kmin=7):
        self.T = Triangle(n, vertex, angles)
        self.n = n
        self.kextra = kextra
        self.kmin = kmin
        self.mb_fac = mb_fac
        self.seed = seed

    def params(self, rpar):
        T = self.T
        mumax = rpar * math.sinh(T.rhomax) * 1.05 + self.kextra
        kmax = max(self.kmin, math.ceil(mumax / T.m))
        Mb = int(40 + math.ceil(self.mb_fac * max(rpar, 1.0) * T.dPQ))
        K = kmax + 1
        Mi = int(2 * K + 60 + 2 * rpar)
        return kmax, Mb, Mi

    def sigma(self, lams, rpar, sectors=("N", "D"), with_vecs=False):
        """Return dict sector -> sigma array over lams (1-D)."""
        T = self.T
        lams = np.asarray(lams, float)
        L = len(lams)
        kmax, Mb, Mi = self.params(rpar)
        rng = np.random.default_rng(self.seed)
        rb, tb, Nr, Nt = T.boundary(Mb)
        ri, ti = T.interior(Mi, rng)
        rho = np.concatenate([rb, ri])
        th = np.concatenate([tb, ti])
        s_pts = np.log(np.tanh(rho / 2))
        order = np.argsort(s_pts)
        inv = np.empty_like(order)
        inv[order] = np.arange(len(order))
        sp_sorted = s_pts[order]
        Fk, Gk = [], []
        for k in range(0, kmax + 1):
            mu = T.m * k
            F, G = radial(lams, mu, sp_sorted)
            Fk.append(F[:, inv])
            Gk.append(G[:, inv])
        out = {}
        sinhb = np.sinh(rb)
        for sec in sectors:
            ks = list(range(0, kmax + 1)) if sec == "N" else list(range(1, kmax + 1))
            cols = []
            for k in ks:
                mu = T.m * k
                F, G = Fk[k], Gk[k]
                Fb, Gb, Fi = F[:, :Mb], G[:, :Mb], F[:, Mb:]
                if sec == "N":
                    bnd = (Nr[None, :] * Gb * np.cos(mu * tb)[None, :] - Nt[None, :] * mu * Fb * np.sin(mu * tb)[None, :]) / sinhb[None, :]
                    bnd = bnd / np.sqrt(1.0 + lams)[:, None]
                    inn = Fi * np.cos(mu * ti)[None, :]
                else:
                    bnd = Fb * np.sin(mu * tb)[None, :]
                    inn = Fi * np.sin(mu * ti)[None, :]
                cols.append(np.concatenate([bnd, inn], axis=1))
            A = np.stack(cols, axis=2)  # (L, M, K)
            cm = np.max(np.abs(A), axis=1, keepdims=True)
            cm[cm == 0] = 1.0
            A = A / cm
            Q, R = np.linalg.qr(A)
            Qb = Q[:, :Mb, :]
            sv = np.linalg.svd(Qb, compute_uv=False)
            out[sec] = sv[:, -1]
        return out


def refine_batch(solver, centers, width, rpar, sec, mode="r", iters=11, npts=21, shrink=5.0):
    """Zoom on minima of sigma near each centre (all centres share rpar).  mode 'r': zoom in r; 'lam': in lambda.
    Returns lists (positions, sigmas)."""
    c = np.array(centers, float)
    C = len(c)
    w = float(width)
    best_sg = np.zeros(C)
    lin = np.linspace(-1, 1, npts)
    for it in range(iters):
        xs = np.abs(c[:, None] + w * lin[None, :])  # (C, npts)
        lams = 0.25 + xs ** 2 if mode == "r" else xs
        sg = solver.sigma(lams.ravel(), rpar, sectors=(sec,))[sec].reshape(C, npts)
        idx = np.argmin(sg, axis=1)
        c = xs[np.arange(C), idx]
        best_sg = sg[np.arange(C), idx]
        w = w / shrink
    return c, best_sg


def refine(solver, x0, width, rpar, sec, mode="r", iters=11):
    c, sg = refine_batch(solver, [x0], width, rpar, sec, mode, iters)
    return float(c[0]), float(sg[0])


def scan(solver, Rmax, step=0.004, chunk=250, thresh=0.4, lam_step=0.0025, sectors=("N", "D"), verbose=True, rmin=0.0, pad=3):
    """All eigenvalues r <= Rmax in the requested sectors.  Local minima of sigma are detected per chunk (with `pad` overlap points
    on each side evaluated with the chunk's own parameters, so a minimum near a chunk edge is not lost), then refined by zooming.
    Returns dict sec -> list of (kind, position, sigma_at_minimum, rpar), kind 'lam' (lambda<1/4) or 'r'."""
    t0 = time.time()
    grid = np.arange(rmin, Rmax + step * 0.5, step)
    cand = {s: [] for s in sectors}
    refined = {s: [] for s in sectors}
    for i0 in range(0, len(grid), chunk):
        lo = max(0, i0 - pad)
        hi = min(len(grid), i0 + chunk + pad)
        g = grid[lo:hi]
        lams = 0.25 + g ** 2
        rpar = float(grid[min(i0 + chunk, len(grid)) - 1])
        out = solver.sigma(lams, rpar, sectors=sectors)
        for s in sectors:
            a = out[s]
            for j in range(i0 - lo, min(i0 + chunk, len(grid)) - lo):
                left = a[j - 1] if j > 0 else np.inf
                right = a[j + 1] if j < len(a) - 1 else np.inf
                if a[j] <= left and a[j] <= right and a[j] < thresh:
                    cand[s].append((grid[lo + j], rpar))
        for s in sectors:
            mine = [c for c in cand[s] if c[1] == rpar]
            if mine:
                rr, sg = refine_batch(solver, [c[0] for c in mine], step, rpar, s)
                for a, b in zip(rr, sg):
                    refined[s].append(("r", float(a), float(b), rpar))
        if verbose:
            print(f"  chunk r<= {rpar:.2f}  ({time.time()-t0:.0f}s)", flush=True)
    res = {s: [] for s in sectors}
    lg = np.arange(0.0, 0.25 + 1e-12, lam_step)
    outl = solver.sigma(lg, 1.0, sectors=sectors)
    for s in sectors:
        sl = outl[s]
        for i in range(len(lg)):
            left = sl[i - 1] if i > 0 else np.inf
            right = sl[i + 1] if i < len(lg) - 1 else np.inf
            if sl[i] <= left and sl[i] <= right and sl[i] < thresh:
                lam, sg = refine(solver, lg[i], lam_step, 1.0, s, mode="lam")
                res[s].append(("lam", float(lam), float(sg), 1.0))
        res[s].extend(refined[s])
    return res
