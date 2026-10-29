# pl_core.py -- exp_photon_limit shared pieces. Builds on l5core.py (link5) and pcore.py (positive_chase), imported unchanged
# from their repository folders. Centre 1/2; spans cos (16) / thesis (6) on |w| < a; A(t)_kl = int g_k(w) g_l(w + t) dw.
#   Q_K   = arch3 - 2 comb_K + P        (Weil form of zeta_{Q(sqrt-3)}: Gamma_C(s), conductor 3, poles at s = 0, 1)
#   Q_e0  = arch108 - 2 comb_e0 + P     (the photon row's window series zeta_K (1 + 2 4^-s)(1 - 3^-s + 3 9^-s), conductor 108)
#   P     = 2 v v^T, v_k = ghat_k(i/2) = int g_k(w) e^{-w/2} dw (= int g_k cosh(w/2), all g_k even)
import math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../link5")); sys.path.insert(0, os.path.join(HERE, "../positive_chase"))
from l5core import Span, dualfree_pieces, gen_eig, sub, SPANS, zero_form   # noqa: E402
from pcore import logderiv_coeffs, I_X                                      # noqa: E402

A46 = {'L/8': math.log(46) / 8, 'L/4': math.log(46) / 4, 'L/2': math.log(46) / 2}

def chi3(n):
    return 0 if n % 3 == 0 else (1 if n % 3 == 1 else -1)

def rK(M):
    """r(n) = sum_{d|n} chi_{-3}(d), n <= M (r(0) = 0)."""
    r = np.zeros(M + 1)
    for d in range(1, M + 1):
        c = chi3(d)
        if c: r[d::d] += c
    return r

def eta0_coeffs(M):
    """coefficients of zeta_K(s)(1 + 2 4^-s)(1 - 3^-s + 3 9^-s): the photon row / 6 on the window (brandt_rows step 1)."""
    r = rK(M); f = {1: 1, 4: 2}; g = {1: 1, 3: -1, 9: 3}
    h = {}
    for a, x in f.items():
        for b, y in g.items(): h[a * b] = h.get(a * b, 0) + x * y
    out = np.zeros(M + 1)
    for m, c in h.items():
        out[m::m] += c * r[1:M // m + 1]
    return out

def LambdaK(M):
    """Lambda_K(n) = Lambda(n)(1 + chi_{-3}(n)), n <= M."""
    c = np.zeros(M + 1); sieve = np.ones(M + 1, bool); sieve[:2] = False
    for i in range(2, int(M ** 0.5) + 1):
        if sieve[i]: sieve[i * i::i] = False
    for q in np.nonzero(sieve)[0]:
        q = int(q); n = q
        while n <= M:
            c[n] = math.log(q) * (1 + chi3(n)); n *= q
    return c

def comb(sp, c):
    """sum_{n < e^{2a}} c(n) n^{-1/2} A(log n)."""
    L = 2 * sp.a; out = np.zeros((22, 22))
    for n in range(2, len(c)):
        if c[n] == 0.0: continue
        t = math.log(n)
        if t >= L: continue
        out += c[n] / math.sqrt(n) * sp.corr(t)
    return out

class Target:
    def __init__(self, a, MC=2 ** 13):
        self.a = a; self.sp = sp = Span(a, MC)
        Pc = dualfree_pieces(sp, 5003, 47)       # p, N0 only enter 'cond' / 'logN0', unused here
        self.Pc = Pc; self.A0 = Pc['A0']; self.arch108 = Pc['arch108']; self.Gamma = Pc['Gamma']
        self.arch3 = self.arch108 + math.log(3 / 108) * self.A0
        M = int(math.exp(2 * a)) + 2
        self.cK = LambdaK(M); self.e0 = eta0_coeffs(M); self.ce0 = logderiv_coeffs(self.e0, M)
        self.combK = comb(sp, self.cK); self.combE0 = comb(sp, self.ce0)
        self.v = sp.ghat(np.array([0.5j]))[:, 0].real
        self.P = 2 * np.outer(self.v, self.v)
        self.QK = self.arch3 - 2 * self.combK + self.P
        self.QK_nopole = self.QK - self.P
        self.Qe0 = self.arch108 - 2 * self.combE0 + self.P

def eig(Q, A0, spn, proj_v=None):
    """generalised eigenvalues (against A0) on a span; with proj_v, on the subspace {x : v.x = 0} of the span (pole-free)."""
    idx = SPANS[spn]; Qs = sub(Q, idx); As = sub(A0, idx)
    if proj_v is None:
        return gen_eig(Qs, As)
    vv = proj_v[idx]
    # basis of {x : vv . x = 0}
    _, _, Vt = np.linalg.svd(vv[None, :]); B = Vt[1:].T
    return gen_eig(B.T @ Qs @ B, B.T @ As @ B)

def rel(Q, Qref, idx):
    d = sub(Q - Qref, idx); r = sub(Qref, idx)
    return float(np.linalg.norm(d, 2) / np.linalg.norm(r, 2))
