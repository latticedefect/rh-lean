"""golden_cone core: the golden pair of a Brandt level, the decomposition W(g)|_V = alpha I + beta T2, the prime-side
function p_l(lambda), box and lattice maxima, and exact sums of squares in Z[omega]. Reuses brandt_sos by import
(compute/sage/brandt_sos/bs_core.py: TestFn, arch_A, prime_powers, primes_upto, Level). See the receipt
compute/receipts/2026-10-29_golden_cone/proposal.md for the definitions."""
import os, sys, math
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'brandt_sos'))
from bs_core import TestFn, arch_A, prime_powers, primes_upto, Level  # noqa: E402

PHI = (1 + 5 ** 0.5) / 2
EPS = {23: +1, 67: +1, 107: -1, 167: -1, 191: -1, 199: +1}   # root numbers (phi_spiral Part 2); a_p = eps on V
LEVELS = [23, 67, 107, 167, 191, 199]
GRID = [1.5, 2, 3, 4, 6, 8, 12, 16, 24, 32, 50, 75, 100]
SCAN = sorted(set(GRID) | set(np.round(np.exp(np.linspace(math.log(1.2), math.log(100), 120)), 6)))
KINDS = ['fejer', 'rcos', 'bump']


# ---------------------------------------------------------------- test-function values (shared by A, B, C)
def fn_values(kind, X):
    """A0 = A(g; N=1) (so A(g; N) = A0 + log N), g(k log l) at prime powers <= X, ghat(0)."""
    T = TestFn(kind, math.log(X) / 2)
    A0 = arch_A(T, 1.0)
    gv = {(l, k): T.g(k * math.log(l)) for (l, k) in prime_powers(X)}
    return dict(kind=kind, X=float(X), A0=A0, gv=gv, ghat0=T.ghat(0.0))


# ---------------------------------------------------------------- golden pair
class Golden:
    """V = ker(B2^2 + B2 - I) in the Brandt module; T_l|_V = a_l I + b_l T2|_V (integers, checked)."""

    def __init__(self, npz):
        self.lev = Level(npz)
        lev = self.lev
        self.p = lev.p
        B2 = lev.B[2]
        Mz = B2 @ B2 + B2 - np.eye(lev.H)
        u, s, vt = np.linalg.svd(Mz)
        self.null_sv = s[-2:].tolist()
        self.next_sv = float(s[-3])
        self.Vb = vt[-2:].T                      # H x 2, orthonormal basis of V (Euclidean)
        self.pinv = np.linalg.pinv(self.Vb)
        self.T2 = self.restrict(B2)
        self.ab = {}
        self.ab_err = 0.0
        self.inv_err = 0.0
        for n, Bn in lev.B.items():
            Tn = self.restrict(Bn)
            a, b, res = self.fit(Tn)
            self.ab[n] = (a, b)
            self.ab_err = max(self.ab_err, abs(a - round(a)), abs(b - round(b)), res)
        self.abi = {n: (int(round(a)), int(round(b))) for n, (a, b) in self.ab.items()}

    def restrict(self, M):
        MV = M @ self.Vb
        self.inv_err = max(getattr(self, 'inv_err', 0.0), float(np.abs(MV - self.Vb @ (self.pinv @ MV)).max()))
        return self.pinv @ MV

    def fit(self, Tn):
        """least squares Tn = a I + b T2 (2x2); returns a, b, max residual."""
        Amat = np.column_stack([np.eye(2).ravel(), self.T2.ravel()])
        sol, *_ = np.linalg.lstsq(Amat, Tn.ravel(), rcond=None)
        res = float(np.abs(Amat @ sol - Tn.ravel()).max())
        return float(sol[0]), float(sol[1]), res

    def weil(self, fv):
        """alpha, beta of W(g)|_V = A(g;p) I - 2 P(g)|_V, plus the span residual. P from bs_core's M(l,k) (l != p);
        the l = p term log p g(k log p) eps^k p^{-k} added to the identity part."""
        lev, p, X = self.lev, self.p, fv['X']
        P = np.zeros((lev.H, lev.H))
        for (l, k), M in lev.M.items():
            if l ** k <= X:
                gval = fv['gv'].get((l, k), 0.0)
                if gval != 0.0:
                    P += math.log(l) * gval * M
        PV = self.restrict(P)
        inv = float(np.abs(P @ self.Vb - self.Vb @ PV).max())
        u, v, res = self.fit(PV)
        k = 1
        while p ** k <= X:
            u += math.log(p) * fv['gv'][(p, k)] * EPS[p] ** k * p ** (-k)
            k += 1
        A = fv['A0'] + math.log(p)
        alpha, beta = A - 2 * u, -2 * v
        return dict(A=A, alpha=alpha, beta=beta, span_res=res / max(1e-300, np.abs(PV).max()) if np.abs(PV).max() > 0 else 0.0,
                    inv_res=inv)


TPLUS, TMINUS = PHI - 1, -PHI     # a_2 in the two embeddings (phi -> phi, phi -> -1/phi)


def cone(alpha, beta):
    Wp, Wm = alpha + beta * TPLUS, alpha + beta * TMINUS
    return dict(Wp=Wp, Wm=Wm, N=alpha * alpha - alpha * beta - beta * beta, Tr=2 * alpha - beta)


# ---------------------------------------------------------------- (B) prime-side function
def cheb_T(k, x):
    """T_k(x) for array x (|x| <= 1 typically)."""
    t0, t1 = np.ones_like(x), x
    if k == 0:
        return t0
    for _ in range(k - 1):
        t0, t1 = t1, 2 * x * t1 - t0
    return t1


def p_l(l, gv, lam):
    """p_l(lambda) = log l sum_k g(k log l) l^{-k/2} 2 T_k(lambda / 2 sqrt l), lambda array."""
    lam = np.asarray(lam, dtype=float)
    x = lam / (2 * math.sqrt(l))
    out = np.zeros_like(lam)
    k = 1
    while (l, k) in gv:
        out += gv[(l, k)] * l ** (-k / 2) * 2 * cheb_T(k, x)
        k += 1
    return math.log(l) * out


def p_ram(l, gv):
    """l | N (N prime): max over a_N = +-1 of log N sum_k g(k log N) a_N^k N^{-k}."""
    vals = []
    for s in (1, -1):
        k, tot = 1, 0.0
        while (l, k) in gv:
            tot += gv[(l, k)] * s ** k * l ** (-k)
            k += 1
        vals.append(math.log(l) * tot)
    return max(vals)


def box_max(l, gv):
    from scipy.optimize import minimize_scalar
    B = 2 * math.sqrt(l)
    grid = np.linspace(-B, B, 20001)
    vals = p_l(l, gv, grid)
    i = int(np.argmax(vals))
    best = float(vals[i])
    lo, hi = grid[max(0, i - 1)], grid[min(len(grid) - 1, i + 1)]
    if hi > lo:
        r = minimize_scalar(lambda t: -float(p_l(l, gv, [t])[0]), bounds=(lo, hi), method='bounded',
                            options=dict(xatol=1e-12))
        best = max(best, -float(r.fun))
    return best


RINGS = {'Z[phi]': (PHI, 1 - PHI), 'Z[sqrt2]': (2 ** 0.5, -2 ** 0.5), 'Z[sqrt3]': (3 ** 0.5, -3 ** 0.5), 'Z': None}


def lattice_vals(ring, l):
    """sigma_1 values of L_l(R) = {x + y w in R : |sigma_1|, |sigma_2| <= 2 sqrt l} (tolerance 1e-9, closed box)."""
    B = 2 * math.sqrt(l) + 1e-9
    if RINGS[ring] is None:
        return np.arange(-math.floor(B), math.floor(B) + 1, dtype=float)
    w, wc = RINGS[ring]
    out = []
    ymax = int(math.ceil(2 * B / (w - wc))) + 1
    for y in range(-ymax, ymax + 1):
        lo = max(-B - y * w, -B - y * wc)
        hi = min(B - y * w, B - y * wc)
        for x in range(int(math.ceil(lo)), int(math.floor(hi)) + 1):
            out.append(x + y * w)
    return np.array(out, dtype=float)


_LAT = {}


def lattice_max(ring, l, gv):
    key = (ring, l)
    if key not in _LAT:
        _LAT[key] = lattice_vals(ring, l)
    return float(p_l(l, gv, _LAT[key]).max())


# ---------------------------------------------------------------- (C) exact squares in Z[w], w^2 = s w + t
class Ring:
    """Z[w] with w^2 = s w + t: phi (s, t) = (1, 1); sqrt D: (0, D)."""

    def __init__(self, name):
        self.name = name
        if name == 'Z[phi]':
            self.s, self.t, self.w, self.wc = 1, 1, PHI, 1 - PHI
        else:
            D = 2 if name == 'Z[sqrt2]' else 3
            self.s, self.t, self.w, self.wc = 0, D, D ** 0.5, -D ** 0.5
        self.gap = self.w - self.wc

    def sq(self, u, v):
        # (u + v w)^2 = u^2 + 2uv w + v^2 (s w + t)
        return u * u + self.t * v * v, 2 * u * v + self.s * v * v

    def emb(self, u, v):
        return u + v * self.w, u + v * self.wc

    def points(self, lo1, hi1, lo2, hi2):
        """all (u, v) with sigma_1 in [lo1, hi1], sigma_2 in [lo2, hi2] (int64 arrays)."""
        vmin = int(math.floor((lo1 - hi2) / self.gap)) - 1
        vmax = int(math.ceil((hi1 - lo2) / self.gap)) + 1
        U, Vv = [], []
        for v in range(vmin, vmax + 1):
            a = max(lo1 - v * self.w, lo2 - v * self.wc)
            b = min(hi1 - v * self.w, hi2 - v * self.wc)
            if b >= a:
                us = np.arange(int(math.ceil(a - 1e-9)), int(math.floor(b + 1e-9)) + 1, dtype=np.int64)
                U.append(us)
                Vv.append(np.full(len(us), v, dtype=np.int64))
        if not U:
            return np.zeros(0, np.int64), np.zeros(0, np.int64)
        return np.concatenate(U), np.concatenate(Vv)

    def sqrt_exact(self, a, b):
        """vectorised: (ok, u, v) with (u + v w)^2 == a + b w exactly."""
        s1 = a + b * self.w
        s2 = a + b * self.wc
        ok = np.zeros(len(a), bool)
        U = np.zeros(len(a), np.int64)
        V = np.zeros(len(a), np.int64)
        good = (s1 > -1e-6) & (s2 > -1e-6)
        r1 = np.sqrt(np.clip(s1, 0, None))
        r2 = np.sqrt(np.clip(s2, 0, None))
        for sg in (1, -1):
            v = np.rint((r1 - sg * r2) / self.gap).astype(np.int64)
            u = np.rint(r1 - v * self.w).astype(np.int64)
            qa, qb = self.sq(u, v)
            hit = good & (~ok) & (qa == a) & (qb == b)
            ok |= hit
            U = np.where(hit, u, U)
            V = np.where(hit, v, V)
        return ok, U, V


def sos(R, a, b, nsq, budget, window=40.0, tries=4000):
    """search a + b w = sum of nsq squares in R (nsq in 2..5). Returns (list of (u, v) or None, candidates tested).
    x1 from the windows nearest sqrt in both embeddings (both signs of sigma_2), ordered by N(remainder)."""
    a, b = int(a), int(b)
    s1, s2 = a + b * R.w, a + b * R.wc
    if s1 < -1e-9 or s2 < -1e-9:
        return None, 0
    if nsq == 1 or (a == 0 and b == 0):
        ok, U, V = R.sqrt_exact(np.array([a], np.int64), np.array([b], np.int64))
        return ([(int(U[0]), int(V[0]))] if ok[0] else None), 1
    if nsq == 2:
        r1, r2 = math.sqrt(max(s1, 0)), math.sqrt(max(s2, 0))
        u, v = R.points(0.0, r1, -r2, r2)
        qa, qb = R.sq(u, v)
        ok, U, V = R.sqrt_exact(a - qa, b - qb)
        if ok.any():
            i = int(np.argmax(ok))
            return [(int(u[i]), int(v[i])), (int(U[i]), int(V[i]))], len(u)
        return None, len(u)
    r1, r2 = math.sqrt(max(s1, 0)), math.sqrt(max(s2, 0))
    cands = []
    for lo2, hi2 in ((max(0.0, r2 - window), r2), (-r2, min(0.0, -r2 + window))):
        u, v = R.points(max(0.0, r1 - window), r1, lo2, hi2)
        cands.append((u, v))
    u = np.concatenate([c[0] for c in cands])
    v = np.concatenate([c[1] for c in cands])
    qa, qb = R.sq(u, v)
    ma, mb = a - qa, b - qb
    m1, m2 = ma + mb * R.w, mb * R.wc + ma
    keep = (m1 > -1e-9) & (m2 > -1e-9)
    order = np.argsort((m1 * m2)[keep], kind='stable')
    idx = np.nonzero(keep)[0][order][:tries]
    tested = len(u)
    for i in idx:
        sub, t = sos(R, ma[i], mb[i], nsq - 1, budget - tested, window, tries=max(50, tries // 20))
        tested += t
        if sub is not None:
            return [(int(u[i]), int(v[i]))] + sub, tested
        if tested > budget:
            break
    return None, tested
