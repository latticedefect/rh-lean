"""hg_common.py -- shared code for exp_hecke_generator (numpy/scipy float64; mpmath for gates/minors). Run under sage -python."""
import os, sys, json, math, time
import numpy as np
from scipy import optimize, linalg, special

HERE = os.path.dirname(os.path.abspath(__file__))
RH = "/Users/tomblackburn/Developer/rh-lean/intake/raw/research/sage_2026-10-24"
EPS = 0.2           # Gaussian regulariser: weight exp(-EPS^2 gamma^2)
MGRID = 41          # points x_i in [-L/2, L/2]; lags t_k = k*delta, k = 0..MGRID-1
OMEGA = complex(-0.5, math.sqrt(3) / 2)


def lambdas(nmax):
    """Lambda for zeta, L(eta), Z0 from pontryagin_index/mp_window.py (imported read-only, argv sanitised)."""
    sys.path.insert(0, os.path.join(RH, "pontryagin_index"))
    old = sys.argv; sys.argv = ["mp_window.py", "46"]
    try:
        import mp_window
    finally:
        sys.argv = old
    lam = mp_window.lambdas(nmax)
    return {k: {n: float(v) for n, v in d.items()} for k, d in lam.items()}


# ------------------------------------------------------------------ Hecke algebra
def build_S(lev, nmax):
    """S(n) = U^{-1/2} M(n) U^{-1/2} (Eichler-orthonormal coordinates) for 1 <= n <= nmax from B_q (Sage, = M U^{-1})."""
    u = lev['u']; H = len(u); p = int(lev['p'])
    Dh = np.sqrt(u); Dhi = 1 / Dh
    Sq = {}
    for q in lev['primes']:
        B = lev['B%d' % q]
        Sq[int(q)] = (Dhi[:, None] * B) * Dh[None, :]
    S = {1: np.eye(H)}
    def Spow(q, k):
        if (q, k) in cache: return cache[(q, k)]
        if k == 0: r = np.eye(H)
        elif k == 1: r = Sq[q]
        else: r = Sq[q] @ Spow(q, k - 1) - q * Spow(q, k - 2)
        cache[(q, k)] = r; return r
    cache = {}
    for n in range(2, nmax + 1):
        m = n; r = np.eye(H)
        q = 2
        while m > 1:
            if m % q == 0:
                k = 0
                while m % q == 0: m //= q; k += 1
                if q not in Sq: raise ValueError("need T_%d" % q)
                r = r @ Spow(q, k)
            q += 1
        S[n] = r
    for q in Sq: assert np.allclose(Sq[q], Sq[q].T, atol=1e-9)
    return S, Sq


def eigenbasis(Sq, seed=1):
    rng = np.random.default_rng(seed)
    qs = sorted(Sq)
    C = sum(rng.normal() * Sq[q] / math.sqrt(q) for q in qs)
    ev, F = np.linalg.eigh((C + C.T) / 2)
    lam = {q: np.einsum('ij,ik,kj->j', F, Sq[q], F) for q in qs}
    # check diagonalisation and distinct eigen-systems
    off = max(np.max(np.abs(F.T @ Sq[q] @ F - np.diag(lam[q]))) for q in qs)
    L = np.array([lam[q] for q in qs]).T
    dmin = min(np.min(np.linalg.norm(L[i] - L[i + 1:], axis=1)) for i in range(len(L) - 1))
    return F, lam, off, dmin


def lam_all(lam_q, nmax, H):
    """lambda_j(n), n <= nmax, from the prime eigenvalues by Hecke multiplicativity."""
    lam = {1: np.ones(H)}
    cache = {}
    def lpow(q, k):
        if (q, k) in cache: return cache[(q, k)]
        r = np.ones(H) if k == 0 else (lam_q[q] if k == 1 else lam_q[q] * lpow(q, k - 1) - q * lpow(q, k - 2))
        cache[(q, k)] = r; return r
    for n in range(2, nmax + 1):
        m = n; r = np.ones(H); q = 2
        while m > 1:
            if m % q == 0:
                k = 0
                while m % q == 0: m //= q; k += 1
                r = r * lpow(q, k)
            q += 1
        lam[n] = r
    return lam


def row_vector(lev, r):
    """e_r = U^{1/2} P_r (unnormalised), P_r = sum_k omega^{rk} e_{x_k} on the CM cells."""
    u = lev['u']; H = len(u); xs = list(lev['CM'])
    P = np.zeros(H, complex)
    for k, a in enumerate(xs): P[a] += OMEGA ** (r * k)
    return np.sqrt(u) * P


def orthobasis(vecs, first=None, tol=1e-9):
    """Modified Gram-Schmidt (twice) with `first` as the first vector; drops near-dependent vectors."""
    Q = []
    seq = ([first] if first is not None else []) + list(vecs)
    for v in seq:
        w = v.astype(complex).copy(); nv = np.linalg.norm(w)
        if nv == 0: continue
        for _ in range(2):
            for q in Q: w -= np.vdot(q, w) * q
        if np.linalg.norm(w) > tol * nv: Q.append(w / np.linalg.norm(w))
    return np.array(Q).T


def unitary_with_first(c, rng):
    """Unitary R with R[:,0] = c (unit), completed by a Haar-random unitary on c's complement (the gauge)."""
    m = len(c)
    Z = rng.normal(size=(m, m)) + 1j * rng.normal(size=(m, m))
    Z[:, 0] = c
    Qm, Rm = np.linalg.qr(Z)
    ph = Rm[0, 0] / abs(Rm[0, 0])
    Qm[:, 0] *= ph            # Qm[:,0] = c exactly (up to rounding)
    return Qm


def haar_unitary(m, rng):
    Z = (rng.normal(size=(m, m)) + 1j * rng.normal(size=(m, m))) / math.sqrt(2)
    Qm, Rm = np.linalg.qr(Z)
    return Qm * (np.diag(Rm) / np.abs(np.diag(Rm)))


# ------------------------------------------------------------------ the window kernel
def lag_grid(L):
    delta = L / (MGRID - 1)
    t = np.arange(MGRID) * delta
    Wt = np.array([MGRID] + [2 * (MGRID - k) for k in range(1, MGRID)], float)   # number of (i, j) pairs with |x_i - x_j| = t_k
    return t, Wt


def zero_sum_kernel(gammas, t, eps=EPS):
    """sum over +-gamma of exp(-eps^2 g^2) e^{i g t} = 2 sum_{g>0} exp(-eps^2 g^2) cos(g t)."""
    g = np.asarray(gammas, float)
    return 2 * np.sum(np.exp(-eps ** 2 * g[None, :] ** 2) * np.cos(np.outer(t, g)), axis=1)


def arch_kernel(t, cond, eps=EPS):
    """(1/pi) int_0^inf exp(-eps^2 r^2) cos(r t) [log(cond/4pi^2) + 2 Re psi(1/2 + i r)] dr."""
    r = np.linspace(0, 60, 600001)
    k = math.log(cond / (4 * math.pi ** 2)) + 2 * np.real(special.psi(0.5 + 1j * r))
    w = np.exp(-eps ** 2 * r ** 2) * k
    out = []
    for tt in t:
        f = w * np.cos(r * tt)
        out.append(np.trapezoid(f, r) / math.pi)
    return np.array(out)


def comb_kernel(t, lam, eps=EPS):
    out = np.zeros(len(t))
    c = 1 / (2 * eps * math.sqrt(math.pi))
    for n, v in lam.items():
        ln = math.log(n)
        out += v / math.sqrt(n) * c * (np.exp(-(ln - t) ** 2 / (4 * eps ** 2)) + np.exp(-(ln + t) ** 2 / (4 * eps ** 2)))
    return out


# ------------------------------------------------------------------ misfit and fits of spectral measures
def coeff(alpha, p, t):
    return np.exp(1j * np.outer(t, alpha)) @ p


def misfit(f, K, Wt):
    return math.sqrt(np.sum(Wt * np.abs(f - K) ** 2) / np.sum(Wt * np.abs(K) ** 2))


def obj_grad_alpha(alpha, p, t, K, Wt):
    E = np.exp(1j * np.outer(t, alpha))          # (k, a)
    f = E @ p
    r = f - K
    obj = np.sum(Wt * np.abs(r) ** 2)
    # d obj / d alpha_a = sum_k Wt 2 Re(conj(r_k) p_a i t_k E_ka)
    ga = 2 * np.real((np.conj(r) * Wt * t) @ (1j * E)) * p
    gp = 2 * np.real((np.conj(r) * Wt) @ E)
    return obj, ga, gp


def fit_measure(alpha0, p0, t, K, Wt, free_mass=True, maxiter=4000):
    """Fit sum_a p_a e^{i alpha_a t} to K: alpha free; masses p = s^2 (free, not normalised) if free_mass, else fixed."""
    m = len(alpha0)
    den = np.sum(Wt * np.abs(K) ** 2)
    if free_mass:
        x0 = np.concatenate([alpha0, np.sqrt(np.maximum(p0, 0))])
        def fun(x):
            a, s = x[:m], x[m:]
            o, ga, gp = obj_grad_alpha(a, s ** 2, t, K, Wt)
            return o / den, np.concatenate([ga, gp * 2 * s]) / den
    else:
        x0 = np.array(alpha0, float)
        def fun(x):
            o, ga, gp = obj_grad_alpha(x, p0, t, K, Wt)
            return o / den, ga / den
    res = optimize.minimize(fun, x0, jac=True, method='L-BFGS-B', options=dict(maxiter=maxiter, maxfun=maxiter * 2, ftol=1e-16, gtol=1e-12))
    x = res.x
    if free_mass: return x[:m], x[m:] ** 2, math.sqrt(res.fun)
    return x, p0, math.sqrt(res.fun)


def quantile_positions(p, tgt_alpha, tgt_p):
    """Assign positions to atoms of masses p (in a random order) by matching cumulative mass to the target measure."""
    o = np.argsort(tgt_alpha); ta = tgt_alpha[o]; tp = tgt_p[o] / tgt_p.sum()
    cdf = np.cumsum(tp)
    cum = np.cumsum(p) - p / 2
    idx = np.searchsorted(cdf, cum / p.sum())
    idx = np.clip(idx, 0, len(ta) - 1)
    return ta[idx]


def fit_hecke_span(Lmat, w, t, K, Wt, c0, maxiter=3000):
    """alpha = Lmat @ c (Lmat: J x nb), masses w fixed. Fit c."""
    den = np.sum(Wt * np.abs(K) ** 2)
    def fun(c):
        a = Lmat @ c
        o, ga, gp = obj_grad_alpha(a, w, t, K, Wt)
        return o / den, (Lmat.T @ ga) / den
    res = optimize.minimize(fun, c0, jac=True, method='L-BFGS-B', options=dict(maxiter=maxiter, maxfun=2 * maxiter, ftol=1e-16, gtol=1e-12))
    return res.x, math.sqrt(res.fun)


# ------------------------------------------------------------------ commutators, projections, gauge
def tl(X):
    m = X.shape[0]
    return X - np.trace(X) / m * np.eye(m)


def comm_ratio(A, T):
    C = A @ T - T @ A
    return np.linalg.norm(C) / (np.linalg.norm(tl(A)) * np.linalg.norm(tl(T)))


def span_projector(mats):
    """Orthonormal basis (Frobenius, real inner product Re tr(A*B)) of span_R{I, mats} of Hermitian matrices, as vectors."""
    m = mats[0].shape[0]
    vs = [np.eye(m).ravel()] + [M.ravel() for M in mats]
    V = np.array([np.concatenate([v.real, v.imag]) for v in vs]).T
    Qm, Rm = np.linalg.qr(V)
    keep = np.abs(np.diag(Rm)) > 1e-10 * np.max(np.abs(np.diag(Rm)))
    return Qm[:, keep]


def proj_residual(A, Qb):
    m = A.shape[0]
    a = np.concatenate([A.ravel().real, A.ravel().imag])
    at = np.concatenate([tl(A).ravel().real, tl(A).ravel().imag])
    r = a - Qb @ (Qb.T @ a)
    return np.linalg.norm(r) / np.linalg.norm(at)


def proj_matrix(A, Qb):
    m = A.shape[0]
    a = np.concatenate([A.ravel().real, A.ravel().imag])
    pa = Qb @ (Qb.T @ a)
    return (pa[:m * m] + 1j * pa[m * m:]).reshape(m, m)


def commutant_distance(A, Ts):
    """Distance of A from the commutant {X : [X, T] = 0 for all T in Ts} (complex-linear), relative to ||tl(A)||."""
    m = A.shape[0]
    I = np.eye(m)
    blocks = [np.kron(T, I) - np.kron(I, T.T) for T in Ts]     # vec(TX - XT) for row-major vec
    Mbig = np.vstack(blocks)
    # null space
    U_, s, Vh = np.linalg.svd(Mbig, full_matrices=False)
    tol = 1e-9 * s[0]
    Nb = Vh[s < tol].conj().T
    # vec(A) row-major: X.ravel(); kron(T, I) vec(X) = vec(T X)? check numerically by caller
    a = A.ravel()
    pa = Nb @ (Nb.conj().T @ a)
    return np.linalg.norm(a - pa) / np.linalg.norm(tl(A)), Nb.shape[1]


def gauge_minimise(A, Ts, Qb, mode, iters=1500, seed=0, verbose=False):
    """Minimise over V in U(m) with V e_0 = e_0 (e_0 = first basis vector) either
       mode='comm': sum_T ||[V A V*, T]||_F^2 / (||tl A||^2 ||tl T||^2), or mode='proj': ||(1-P)(V A V*)||^2/||tl A||^2.
       Riemannian gradient descent V <- exp(Omega) V, Omega skew-Hermitian with zero row/column 0, Armijo + BB steps."""
    m = A.shape[0]
    nA = np.linalg.norm(tl(A)) ** 2
    nT = [np.linalg.norm(tl(T)) ** 2 for T in Ts]
    def F(X):
        if mode == 'comm':
            v = 0; M = np.zeros_like(X)
            for T, n in zip(Ts, nT):
                C = X @ T - T @ X
                v += np.linalg.norm(C) ** 2 / n
                M += (T @ (T @ X - X @ T) - (T @ X - X @ T) @ T) / n      # [T, [T, X]]
            return v / nA, (X @ M - M @ X) / nA
        else:
            P = proj_matrix(X, Qb); E = X - P
            v = np.linalg.norm(E) ** 2
            return v / nA, (X @ E - E @ X) / nA
    X = A.copy()
    val, Y = F(X)
    hist = [val]
    step = 1.0
    Gprev = None; Oprev = None
    for it in range(iters):
        G = (Y - Y.conj().T) / 2
        G[0, :] = 0; G[:, 0] = 0
        g2 = np.linalg.norm(G) ** 2
        if g2 < 1e-28: break
        if Gprev is not None:
            s = Oprev; yv = G - Gprev
            sy = np.real(np.vdot(s, yv))
            if sy > 0: step = min(max(np.real(np.vdot(s, s)) / sy / 2, 1e-6), 1e3)
        # descent direction Omega = +t*G  (df = -2 Re<Omega, skew Y>, so f decreases along +G)
        tstep = step
        for _ in range(40):
            Om = tstep * G
            E = linalg.expm(Om)
            Xn = E @ X @ E.conj().T
            vn, Yn = F(Xn)
            if vn <= val - 1e-4 * 2 * tstep * g2: break
            tstep /= 2
        else:
            break
        Gprev = G; Oprev = tstep * G
        X, val, Y = Xn, vn, Yn
        hist.append(val)
        step = tstep * 1.5
    return X, math.sqrt(max(val, 0)), hist
