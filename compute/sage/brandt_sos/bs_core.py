"""brandt_sos core: test functions, the archimedean term A(g), the Weil operator P(g) on a Brandt module, the
Dirichlet-form certificate, gap bounds. Pure numpy/scipy (run with `sage -python`). See the receipt
compute/receipts/2026-10-29_brandt_sos/proposal.md for the definitions."""
import math
import numpy as np
from scipy.integrate import quad

EULER = 0.5772156649015329


# ---------------------------------------------------------------- test functions (g(0) = 1)
class TestFn:
    """g = h * h~ (positive type) for kind in {fejer, rcos, bump, osc}; or g given directly (kind 'bad')."""

    def __init__(self, kind, a):
        self.kind, self.a = kind, float(a)
        a = self.a
        if kind == 'fejer':
            self._h = lambda x: max(0.0, 1.0 - abs(x) / a)
        elif kind == 'rcos':
            self._h = lambda x: math.cos(math.pi * x / (2 * a)) ** 2 if abs(x) <= a else 0.0
        elif kind == 'bump':
            self._h = lambda x: math.exp(-1.0 / (1.0 - (x / a) ** 2)) if abs(x) < a else 0.0
        elif kind == 'osc':
            self._h = lambda x: (math.cos(math.pi * x / (2 * a)) ** 2) * (1 - 3 * x * x / (a * a)) if abs(x) <= a else 0.0
        elif kind == 'bad':
            self._h = None
        else:
            raise ValueError(kind)
        if self._h is not None:
            n2 = quad(lambda x: self._h(x) ** 2, -a, a, limit=200, epsabs=1e-14, epsrel=1e-13)[0]
            self._c = 1.0 / math.sqrt(n2)
        self._cache = {}

    def h(self, x):
        return self._c * self._h(x)

    def g(self, x):
        x = abs(float(x))
        a = self.a
        if x >= 2 * a:
            return 0.0
        if self.kind == 'bad':
            return 1.0 - (x / (2 * a)) ** 2
        key = round(x, 15)
        if key not in self._cache:
            pts = [0.0, x] if 0.0 < x - a < a else None
            val = quad(lambda t: self._h(t) * self._h(t - x), x - a, a, limit=200, epsabs=1e-14, epsrel=1e-12,
                       points=[p for p in (0.0, x) if x - a < p < a] or None)[0]
            self._cache[key] = self._c ** 2 * val
        return self._cache[key]

    def ghat(self, r):
        """ĝ(r) = ∫ g(x) e^{irx} dx."""
        a = self.a
        if self.kind == 'bad':
            c = 2 * a
            if abs(r) < 1e-6:
                return 4 * c / 3
            return 4 * (math.sin(c * r) - c * r * math.cos(c * r)) / (c * c * r ** 3)
        if abs(r) < 1e-12:
            hh = 2 * quad(lambda x: self.h(x), 0, a, limit=200, epsabs=1e-14)[0]
        else:
            hh = 2 * quad(lambda x: self.h(x), 0, a, weight='cos', wvar=r, limit=400)[0]
        return hh * hh


def arch_A(T, p):
    """A(g) = g(0) log(p/4π²) + 2[−γ g(0) + ∫_0^∞ (g(0) − g(x))/(e^x − 1) dx], g(0) = 1."""
    a2 = 2 * T.a
    f = lambda x: (1.0 - T.g(x)) / math.expm1(x) if x > 0 else 0.0
    I = quad(f, 0.0, a2, limit=400, epsabs=1e-13, epsrel=1e-11)[0] - math.log(-math.expm1(-a2))
    return math.log(p / (4 * math.pi ** 2)) + 2 * (-EULER + I)


def primes_upto(n):
    s = [True] * (n + 1)
    s[0:2] = [False, False]
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = [False] * len(s[i * i::i])
    return [i for i in range(n + 1) if s[i]]


def prime_powers(X, exclude=()):
    """[(ℓ, k)] with ℓ^k ≤ X, ℓ prime not in exclude."""
    out = []
    for l in primes_upto(int(X)):
        if l in exclude:
            continue
        k = 1
        while l ** k <= X:
            out.append((l, k))
            k += 1
    return out


# ---------------------------------------------------------------- Brandt operators
class Level:
    def __init__(self, npz):
        z = np.load(npz)
        self.p = int(z['p'])
        self.w = z['w'].astype(float)
        self.d = 1.0 / self.w
        self.H = len(self.w)
        self.B = {int(k[1:]): z[k].astype(float) for k in z.files if k.startswith('B') and k[1:].isdigit()}
        self.Xmax = max(self.B)
        # M(ℓ,k) = ℓ^{-k}[B(ℓ^k) − ℓ B(ℓ^{k−2})]
        self.M = {}
        I = np.eye(self.H)
        for (l, k) in prime_powers(self.Xmax, exclude=(self.p,)):
            Bk = self.B[l ** k]
            Bk2 = I if k == 2 else (self.B[l ** (k - 2)] if k > 2 else 0 * I)
            self.M[(l, k)] = (Bk - l * Bk2) / float(l ** k)
        sd = np.sqrt(self.d)
        u = sd / np.linalg.norm(sd)
        Q, _ = np.linalg.qr(np.column_stack([u, np.eye(self.H)[:, :self.H - 1]]))
        self.u = u
        self.V = Q[:, 1:]          # orthonormal basis of the cusp space in symmetrised coordinates
        self.sd = sd

    def P(self, T):
        X = math.exp(2 * T.a)
        P = np.zeros((self.H, self.H))
        for (l, k), M in self.M.items():
            if l ** k <= X:
                gv = T.g(k * math.log(l))
                if gv != 0.0:
                    P += math.log(l) * gv * M
        return P

    def r_formula(self, T):
        X = math.exp(2 * T.a)
        return sum(math.log(l) * T.g(k * math.log(l)) * (1 + l ** (-k)) for (l, k) in prime_powers(min(X, self.Xmax), (self.p,)))

    def deligne_sum(self, T):
        X = math.exp(2 * T.a)
        return 2 * sum(math.log(l) * abs(T.g(k * math.log(l))) * l ** (-k / 2) for (l, k) in prime_powers(min(X, self.Xmax), (self.p,)))

    def sym(self, P):
        return (self.sd[:, None] * P) / self.sd[None, :]

    def cusp_eigs(self, P):
        S = self.sym(P)
        S = 0.5 * (S + S.T)
        return np.linalg.eigvalsh(self.V.T @ S @ self.V)


def offdiag_min(P):
    O = P - np.diag(np.diag(P))
    m = np.where(np.eye(len(P), dtype=bool), np.inf, O)
    return float(m.min()), int((O < -1e-12).sum())


def reversibility_defect(P, d):
    GP = d[:, None] * P
    return float(np.abs(GP - GP.T).max() / max(1e-300, np.abs(GP).max()))


def identity_check(P, d, A, r, rng, trials=5):
    """max relative error of xᵀG𝒲x vs (A−2r)Σd x² + Σ_{i<j} 2 d_i P_ij (x_i − x_j)² on random x."""
    H = len(d)
    W = A * np.eye(H) - 2 * P
    err = 0.0
    iu = np.triu_indices(H, 1)
    for _ in range(trials):
        x = rng.standard_normal(H)
        lhs = x @ (d[:, None] * W) @ x
        diff = (x[:, None] - x[None, :]) ** 2
        rhs = (A - 2 * r) * np.sum(d * x * x) + np.sum((2 * d[:, None] * P * diff)[iu])
        err = max(err, abs(lhs - rhs) / max(1.0, abs(lhs)))
    return err


def cheeger(P, d, exact_max_H=20):
    """h_G and D for edge weights d_i P_ij (i≠j), measure d. Exact by enumeration if H ≤ exact_max_H,
    else min over sweep cuts of the Fiedler vector (an upper bound for h_G). Returns (h, D, exact?)."""
    H = len(d)
    Wt = d[:, None] * P
    np.fill_diagonal(Wt, 0.0)
    Wt = 0.5 * (Wt + Wt.T)
    D = float((P - np.diag(np.diag(P))).sum(axis=1).max())
    vol = d.sum()
    if H <= exact_max_H:
        best = np.inf
        idx = np.arange(H)
        n = 1 << (H - 1)  # vertex H-1 always outside S (S and complement symmetric; take the side with μ ≤ vol/2)
        bits = ((np.arange(1, n)[:, None] >> idx[None, :H - 1]) & 1).astype(float)
        bits = np.column_stack([bits, np.zeros(len(bits))])
        for side in (bits, 1 - bits):
            mu = side @ d
            cut = np.einsum('si,ij,sj->s', side, Wt, 1 - side)
            ok = mu <= vol / 2 + 1e-12
            if ok.any():
                best = min(best, float((cut[ok] / mu[ok]).min()))
        return best, D, True
    sd = np.sqrt(d)
    L = np.diag(Wt.sum(axis=1)) - Wt
    Ls = L / sd[:, None] / sd[None, :]
    ev, evec = np.linalg.eigh(0.5 * (Ls + Ls.T))
    best = np.inf
    for col in range(1, min(4, H)):
        f = evec[:, col] / sd
        order = np.argsort(f)
        for o in (order, order[::-1]):
            S = np.zeros(H)
            for t in range(H - 1):
                S[o[t]] = 1.0
                mu = S @ d
                if mu > vol / 2 + 1e-12:
                    break
                cut = S @ Wt @ (1 - S)
                best = min(best, cut / mu)
    return float(best), D, False


def random_control(P, d, r, rng):
    """Same support pattern and row sums r, d-reversible, nonnegative off-diagonal; weights perturbed by U[0.5,1.5]."""
    H = len(d)
    S = d[:, None] * P
    np.fill_diagonal(S, 0.0)
    S = 0.5 * (S + S.T)
    U = rng.uniform(0.5, 1.5, (H, H))
    U = np.triu(U, 1)
    U = U + U.T
    S2 = S * U
    P2 = S2 / d[:, None]
    np.fill_diagonal(P2, r - P2.sum(axis=1))
    return P2
