"""core.py -- closed-form pole-free window forms Q = Arch - Comb on fixed-shape trigonometric spans, at mpmath precision.

Span: G_k(x) = sum_r C[k][r] cos(pi a_r x), x = u/L in [-1/2, 1/2]  (g_k(u) = G_k(u/L), support |u| < L/2).
  A_L(t) = L * At(t/L),  At(s) = C J(s) C^T,  J_ab(s) = int_{-1/2}^{1/2-s} cos(pi a x) cos(pi b (x+s)) dx  (closed form).
  J(s) is linear in f(s) = [cos(pi a s)]_a + [sin(pi a s)]_a + [(1-s) cos(pi a s)]_a  ->  At(s) = sum_r B_r f_r(s).
Thesis normalization (mp_window.py / fl_windows.py):
  Comb = 2 sum_{n < e^L} Lambda(n) n^{-1/2} A(log n);  Arch = A0 c_F + 2 [ int_0^L (A0 - A(t)) K_F(t) dt + A0 tail_F(L) ];
  Pole = 2 M0 M0^T, M0_k = int g_k cosh(u/2) du.
"""
import mpmath as mp

SPANS = {}

def span_def(name):
    """returns (alist, C) with C as list of rows (mpf)."""
    if name == 'T':      # cos(2 pi k u/L) cos^2(pi u/L), k = 0..15
        alist = list(range(0, 34, 2))
        idx = {a: i for i, a in enumerate(alist)}
        C = []
        for k in range(16):
            row = [mp.mpf(0)] * len(alist)
            row[idx[2 * k]] += mp.mpf(1) / 2
            row[idx[2 * k + 2]] += mp.mpf(1) / 4
            row[idx[abs(2 * k - 2)]] += mp.mpf(1) / 4
            C.append(row)
        return alist, C
    if name == '0':      # cos(2 pi k u/L), k = 0..15, untapered
        alist = list(range(0, 32, 2))
        C = [[mp.mpf(1) if j == k else mp.mpf(0) for j in range(16)] for k in range(16)]
        return alist, C
    raise ValueError(name)


class Span:
    def __init__(self, name):
        self.name = name
        self.alist, self.C = span_def(name)
        self.R = len(self.alist)
        self.M = len(self.C)
        R = self.R
        pi = mp.pi
        # T[a][b] = dict r -> coeff, f index: r in [0,R): cos(pi a_r s); [R,2R): sin; [2R,3R): (1-s)cos
        T = [[{} for _ in range(R)] for _ in range(R)]
        def add(d, r, v):
            d[r] = d.get(r, 0) + v
        def SC(c):   # sin(pi c/2), cos(pi c/2) for integer c
            c4 = c % 4
            return [(0, 1), (1, 0), (0, -1), (-1, 0)][c4]
        for i, a in enumerate(self.alist):
            for j, b in enumerate(self.alist):
                d = T[i][j]
                c1 = a + b
                if c1 == 0:
                    add(d, 2 * R + j, mp.mpf(1) / 2)
                else:
                    S1, C1 = SC(c1); f = 1 / (2 * pi * c1)
                    add(d, i, S1 * f); add(d, R + i, -C1 * f); add(d, j, S1 * f); add(d, R + j, -C1 * f)
                c2 = a - b
                if c2 == 0:
                    add(d, 2 * R + j, mp.mpf(1) / 2)
                else:
                    S2, C2 = SC(c2); f = 1 / (2 * pi * c2)
                    add(d, i, S2 * f); add(d, R + i, -C2 * f); add(d, j, S2 * f); add(d, R + j, C2 * f)
        self.T = T
        # B_r = C T_r C^T
        M = self.M
        self.B = []
        for r in range(3 * R):
            Tr = [[T[i][j].get(r, 0) for j in range(R)] for i in range(R)]
            Br = [[mp.mpf(0)] * M for _ in range(M)]
            nz = [(i, j, Tr[i][j]) for i in range(R) for j in range(R) if Tr[i][j] != 0]
            for k in range(M):
                for l in range(M):
                    s = mp.mpf(0)
                    for (i, j, v) in nz:
                        ck = self.C[k][i]; cl = self.C[l][j]
                        if ck and cl:
                            s += ck * cl * v
                    Br[k][l] = s
            # symmetrize (At is symmetric for even functions)
            for k in range(M):
                for l in range(k):
                    v = (Br[k][l] + Br[l][k]) / 2; Br[k][l] = v; Br[l][k] = v
            self.B.append(Br)
        self.nzr = [r for r in range(3 * R) if any(self.B[r][k][l] != 0 for k in range(M) for l in range(M))]

    def fvec(self, s):
        """f(s) as list of 3R mpf."""
        R = self.R
        out = [mp.mpf(0)] * (3 * R)
        e = mp.expjpi(2 * s)           # all a are even: cos(pi a s) = Re e^{i pi a s} = Re (e^{2 i pi s})^{a/2}
        z = mp.mpc(1)
        powers = {0: z}
        amax = max(self.alist)
        for m in range(1, amax // 2 + 1):
            z = z * e; powers[m] = z
        for r, a in enumerate(self.alist):
            p = powers[a // 2]
            out[r] = p.real; out[R + r] = p.imag; out[2 * R + r] = (1 - s) * p.real
        return out

    def combine(self, coeffs):
        """sum_r B_r coeffs[r]  (M x M list)."""
        M = self.M
        out = [[mp.mpf(0)] * M for _ in range(M)]
        for r in self.nzr:
            c = coeffs[r]
            if c == 0: continue
            Br = self.B[r]
            for k in range(M):
                rowo = out[k]; rowb = Br[k]
                for l in range(k, M):
                    rowo[l] += rowb[l] * c
        for k in range(M):
            for l in range(k):
                out[k][l] = out[l][k]
        return out

    def At(self, s):
        return self.combine(self.fvec(s))

    def M0(self, L):
        b = L / 2
        H = []
        for a in self.alist:
            al = mp.pi * a
            H.append(2 * (b * mp.sinh(b / 2) * mp.cospi(mp.mpf(a) / 2) + al * mp.cosh(b / 2) * mp.sinpi(mp.mpf(a) / 2)) / (al ** 2 + b ** 2))
        return [L * mp.fsum(self.C[k][r] * H[r] for r in range(self.R)) for k in range(self.M)]

    def ghat(self, L, tau):
        """ghat_k(tau) = int g_k(u) cos(tau u) du (tau may be complex)."""
        beta = tau * L
        H = []
        for a in self.alist:
            al = mp.pi * a
            d = al - beta; sm = al + beta
            t1 = mp.sin(d / 2) / d if abs(d) > mp.mpf(10) ** (-mp.mp.dps // 2) else mp.mpf(1) / 2
            t2 = mp.sin(sm / 2) / sm if abs(sm) > mp.mpf(10) ** (-mp.mp.dps // 2) else mp.mpf(1) / 2
            H.append(t1 + t2)
        return [L * mp.fsum(self.C[k][r] * H[r] for r in range(self.R)) for k in range(self.M)]


# ------------------------------------------------------------------ archimedean data
def arch_spec(F):
    """(kernel K(t), constant c, tail(L))"""
    if F == 'zeta':
        K = lambda t: mp.exp(-t / 2) / (-mp.expm1(-2 * t))
        c = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
        tail = lambda L: mp.nsum(lambda k: mp.exp(-(mp.mpf(1) / 2 + 2 * k) * L) / (mp.mpf(1) / 2 + 2 * k), [0, mp.inf])
    elif F == 'eta':
        K = lambda t: mp.exp(-t / 2) / (-mp.expm1(-t))
        c = mp.log(mp.mpf(108) / (4 * mp.pi ** 2)) + 2 * mp.digamma(mp.mpf(1) / 2)
        tail = lambda L: mp.nsum(lambda k: mp.exp(-(mp.mpf(1) / 2 + k) * L) / (mp.mpf(1) / 2 + k), [0, mp.inf])
    elif F in ('DH', 'chi4'):
        q = 5 if F == 'DH' else 4
        K = lambda t: mp.exp(-3 * t / 2) / (-mp.expm1(-2 * t))
        c = mp.digamma(mp.mpf(3) / 4) + mp.log(mp.mpf(q) / mp.pi)
        tail = lambda L: mp.nsum(lambda k: mp.exp(-(mp.mpf(3) / 2 + 2 * k) * L) / (mp.mpf(3) / 2 + 2 * k), [0, mp.inf])
    else:
        raise ValueError(F)
    return K, c, tail


class ArchGL:
    """precomputed f_r(0) - f_r(s_i) at GL nodes on [0,1] (L independent)."""
    def __init__(self, span, nodes):
        self.span = span
        xs, ws = gl_nodes(nodes)
        self.s = [(x + 1) / 2 for x in xs]; self.w = [w / 2 for w in ws]
        f0 = span.fvec(mp.mpf(0))
        self.d = [[f0[r] - fr for r, fr in enumerate(span.fvec(s))] for s in self.s]
        self.f0 = f0

    def arch(self, L, F, spec_cache={}):
        if F not in spec_cache:
            spec_cache[F] = arch_spec(F)
        K, c, tail = spec_cache[F]
        R3 = 3 * self.span.R
        coeff = [mp.mpf(0)] * R3
        for s, w, d in zip(self.s, self.w, self.d):
            kw = w * K(L * s)
            for r in self.span.nzr:
                coeff[r] += d[r] * kw
        I = self.span.combine([L * L * x for x in coeff])          # int_0^L (A0 - A(t)) K(t) dt
        A0 = self.span.combine([L * x for x in self.f0])
        tl = tail(L)
        M = self.span.M
        return [[A0[k][l] * (c + 2 * tl) + 2 * I[k][l] for l in range(M)] for k in range(M)], A0


_GL = {}
def gl_nodes(n):
    if n in _GL: return _GL[n]
    xs, ws = [], []
    # Golub-Welsch via mpmath: use mp.gauss_quadrature if present, else Newton on Legendre
    for i in range(1, n + 1):
        x = mp.cos(mp.pi * (i - mp.mpf(1) / 4) / (n + mp.mpf(1) / 2))
        for _ in range(100):
            p0, p1 = mp.mpf(1), x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < mp.mpf(10) ** (-mp.mp.dps - 3): break
        p0, p1 = mp.mpf(1), x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        dp = n * (x * p1 - p0) / (x * x - 1)
        xs.append(x); ws.append(2 / ((1 - x * x) * dp * dp))
    _GL[n] = (xs, ws)
    return xs, ws


# ------------------------------------------------------------------ Lambda lists (n <= nmax), mp
def primes_upto(n):
    sv = [True] * (n + 1); sv[0] = sv[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sv[i]:
            for j in range(i * i, n + 1, i): sv[j] = False
    return [i for i in range(n + 1) if sv[i]]


def lam_zeta(nmax):
    out = {}
    for q in primes_upto(nmax):
        n = q
        while n <= nmax:
            out[n] = mp.log(q); n *= q
    return out


def lam_eta(nmax):
    """verbatim logic of mp_window.py lambdas() key 'eta'."""
    le = {}
    for q in primes_upto(nmax):
        lq = mp.log(q)
        cube = (q % 3 == 1) and pow(2, (q - 1) // 3, q) == 1
        k, n = 1, q
        while n <= nmax:
            if q in (2, 3): te = 0
            elif q % 3 == 2: te = 2 if k % 2 == 0 else 0
            elif cube: te = 2
            else: te = 2 if k % 3 == 0 else -1
            if te: le[n] = te * lq
            k += 1; n *= q
    return le


def lam_from_coef(coef, nmax):
    """formal -f'/f (common.py lambda_from_coef), divisor lists by sieve."""
    divs = [[] for _ in range(nmax + 1)]
    for d in range(2, nmax + 1):
        for m in range(2 * d, nmax + 1, d):
            divs[m].append(d)
    a = [mp.mpf(0)] + [mp.mpf(coef(n)) for n in range(1, nmax + 1)]
    Lm = [mp.mpf(0)] * (nmax + 1)
    for n in range(2, nmax + 1):
        s = a[n] * mp.log(n)
        for d in divs[n]:
            s -= a[n // d] * Lm[d]
        Lm[n] = s
    return {n: Lm[n] for n in range(2, nmax + 1) if Lm[n] != 0}


def KAP():
    return (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)


def lam_DH(nmax):
    k = KAP(); A5 = [0, 1, k, -k, -1]
    return lam_from_coef(lambda n: A5[n % 5], nmax)


def lam_chi4(nmax):
    CH4 = [0, 1, 0, -1]
    return lam_from_coef(lambda n: CH4[n % 4], nmax)


# ------------------------------------------------------------------ linear algebra
def chol_inv(Nm):
    Lc = mp.cholesky(mp.matrix(Nm))
    return Lc, mp.inverse(Lc)


def geig(Q, Li, vectors=False):
    X = Li * mp.matrix(Q) * Li.T
    X = (X + X.T) / 2
    if vectors:
        ev, V = mp.eigsy(X)
        order = sorted(range(len(ev)), key=lambda i: ev[i])
        return [ev[i] for i in order], [[V[r, i] for r in range(V.rows)] for i in order], X
    ev = mp.eigsy(X, eigvals_only=True)
    return sorted([ev[i] for i in range(len(ev))]), None, X


def compress_eigs(X, u):
    """eigenvalues of X restricted to u-perp (Cholesky coordinates), via Householder."""
    n = X.rows
    u = mp.matrix(u)
    nu = mp.sqrt(sum(u[i] ** 2 for i in range(n)))
    v = mp.matrix(n, 1)
    for i in range(n): v[i] = u[i]
    sgn = 1 if u[0] >= 0 else -1
    v[0] += sgn * nu
    vv = sum(v[i] ** 2 for i in range(n))
    H = mp.eye(n) - (2 / vv) * (v * v.T)
    Y = H * X * H
    Z = mp.matrix(n - 1, n - 1)
    for i in range(1, n):
        for j in range(1, n):
            Z[i - 1, j - 1] = (Y[i, j] + Y[j, i]) / 2
    ev = mp.eigsy(Z, eigvals_only=True)
    return sorted([ev[i] for i in range(len(ev))])
