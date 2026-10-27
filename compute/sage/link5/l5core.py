# l5core.py -- shared machinery for exp_link5 (float64 numpy; mpmath spot checks elsewhere).
# Spans: joint_weil shapes with the window length L replaced by 2a (support |w| < a), as dr_forms.py with L -> 2a:
#   beta_a(w) = S((a - |w|)/delta), delta = min(a/2, 1/4); cos_a: cos(2 pi k w/(2a)) beta, k = 0..15;
#   thesis_a: cosh(w/2)b, cos(0.9 pi w/(2a))b, w sinh(w/2)b, Gaussians of width a/2, a/4, a/8 times b.
import math, json
import numpy as np
INTAKE = "/Users/tomblackburn/Developer/rh-lean/intake/raw/research/sage_2026-10-24"
BR = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/"
RC = "/Users/tomblackburn/Developer/rh-lean/compute/receipts/"
FIXCELL = {5003: 0, 20021: 2, 50021: 2}
NAMES = ['cos%d' % k for k in range(16)] + ['cosh', 'cos_tc', 'wsinh', 'G/2', 'G/4', 'G/8']
SPANS = {'cos': list(range(16)), 'thesis': list(range(16, 22))}

def Sx(x):
    x = np.asarray(x, float); out = np.zeros_like(x); inn = (x > 0) & (x < 1)
    e1 = np.exp(-1 / x[inn]); e2 = np.exp(-1 / (1 - x[inn])); out[inn] = e1 / (e1 + e2); out[x >= 1] = 1.0
    return out

class Span:
    def __init__(self, a, MC=2 ** 13):
        self.a = a; self.delta = min(a / 2, 0.25); self.MC = MC
        self.w = np.linspace(-a, a, MC + 1); self.dx = self.w[1] - self.w[0]
        self.wt = np.full(MC + 1, self.dx); self.wt[0] = self.wt[-1] = self.dx / 2   # (endpoints are zero anyway)
        self.G = self.f(self.w)
        self.A0 = self.corr(0.0)
    def f(self, w):
        a = self.a; L = 2 * a
        b = Sx((a - np.abs(w)) / self.delta)
        out = [np.cos(2 * math.pi * k * w / L) * b for k in range(16)]
        out += [np.cosh(w / 2) * b, np.cos(0.9 * math.pi * w / L) * b, w * np.sinh(w / 2) * b]
        out += [np.exp(-w ** 2 / (2 * s ** 2)) * b for s in (L / 4, L / 8, L / 16)]
        return np.array(out)
    def corr(self, t):
        """A_kl(t) = int g_k(w) g_l(w + t) dw (22 x 22)."""
        Gs = self.f(self.w + t)
        return (self.G * self.wt) @ Gs.T
    def ghat(self, z):
        z = np.atleast_1d(np.asarray(z, complex)); out = np.zeros((22, len(z)), complex)
        for i in range(0, len(z), 256):
            E = np.exp(1j * np.outer(self.w, z[i:i + 256])) * self.wt[:, None]
            out[:, i:i + 256] = self.G @ E
        return out

def gl(n, lo, hi):
    x, w = np.polynomial.legendre.leggauss(n)
    return lo + (hi - lo) * (x + 1) / 2, w * (hi - lo) / 2

def lam_eta(nmax):
    """Lambda_eta(n) for n <= nmax (dr_forms.py lam_eta): dict n -> value."""
    sieve = [True] * (nmax + 1); sieve[0] = sieve[1] = False
    for i in range(2, int(nmax ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, nmax + 1, i): sieve[j] = False
    le = {}
    for q in range(2, nmax + 1):
        if not sieve[q]: continue
        cube = (q % 3 == 1) and pow(2, (q - 1) // 3, q) == 1
        k, n = 1, q
        while n <= nmax:
            if q in (2, 3): te = 0
            elif q % 3 == 2: te = 2 if k % 2 == 0 else 0
            elif cube: te = 2
            else: te = 2 if k % 3 == 0 else -1
            if te: le[n] = te * math.log(q)
            k += 1; n *= q
    return le

def dualfree_pieces(sp, p, N0, nGL=600):
    """A0, arch108, Gamma_corr, comb_eta^{1s}, conductor term coefficient; formulas of dr_forms.py with L -> 2a."""
    import mpmath as mpm
    L = 2 * sp.a
    t, wt = gl(nGL, 0.0, L)
    K = np.exp(-t / 2) / (1 - np.exp(-t))
    A0 = sp.A0; I108 = np.zeros((22, 22)); Gam = np.zeros((22, 22))
    for ti, wi, Ki in zip(t, wt, K):
        At = sp.corr(ti)
        I108 += wi * (A0 - At) * Ki
        Gam += wi * At * math.exp(-ti / 2)
    c108 = float(mpm.log(mpm.mpf(108) / (4 * mpm.pi ** 2)) + 2 * mpm.digamma(mpm.mpf(1) / 2))
    tail = float(mpm.nsum(lambda k: mpm.exp(-(mpm.mpf(1) / 2 + k) * L) / (mpm.mpf(1) / 2 + k), [0, mpm.inf]))
    arch108 = A0 * (c108 + 2 * tail) + 2 * I108
    le = lam_eta(int(math.exp(L)) + 1)
    comb = np.zeros((22, 22))
    for n, v in le.items():
        tn = math.log(n)
        if tn >= L: continue
        comb += v / math.sqrt(n) * sp.corr(tn)
    return dict(A0=A0, arch108=arch108, Gamma=Gam, comb_eta1=comb, cond=math.log(p / (108 * N0)), logN0=math.log(N0))

def load_D(p, ext=None):
    if ext:
        Z = np.load(ext); D = Z["D_r1"].real.copy()
    else:
        Z = np.load(BR + "rows_%d.npz" % p); D = Z["D_f%d_r1" % FIXCELL[p]].real.copy()
    D[0] = 0; return D

def combD_cs(sp, p, D, zeros_w, X=5.0, TM=3500.0, DT=0.01):
    """comb_D^rem = I_X - sum_{zeros of P_D, Re w > X} H(2 - w) (dr_check5.py), all 22 functions."""
    nz = np.nonzero(D)[0]; N0 = int(nz[0]); nz = nz[nz > N0]
    lr = np.log(nz / N0); r = D[nz] / D[N0]
    w0 = np.abs(r) * np.exp(-X * lr); keep = w0 > 1e-22 * w0.max(); lr, r = lr[keep], r[keep]
    tail = float(np.sum(w0[keep][-max(1, len(lr) // 10):]))
    tau = np.arange(0, TM + DT / 2, DT); w = X + 1j * tau
    num = np.zeros(len(w), complex); den = np.ones(len(w), complex)
    for i in range(0, len(w), 2000):
        E = np.exp(-np.outer(w[i:i + 2000], lr)); num[i:i + 2000] = E @ (lr * r); den[i:i + 2000] = 1 + E @ r
    Gw = num / den
    gh = sp.ghat(-tau + 1j * (X - 1.5))
    wq = np.full(len(tau), DT); wq[0] = wq[-1] = DT / 2
    IX = ((gh * (wq * Gw)) @ gh.T).real / math.pi
    zs = [z for z in zeros_w if z[0] > X]
    if zs:
        gz = sp.ghat(np.array([-1j * (complex(2 - z[0], z[1]) - 0.5) for z in zs]))
        ZS = 2 * (gz @ gz.T).real
    else:
        ZS = np.zeros((22, 22))
    return IX - ZS, dict(N0=N0, nterms=len(lr), tail_lastdecile=tail, min_den=float(np.min(np.abs(den))),
                         gh_end=float(np.max(np.abs(gh[:, -1])) ** 2), nzeros=len(zs), IX=IX, ZS=ZS)

def zero_form(sp, zs):
    """sum over zeros rho = (beta, gamma, mult) in the upper half plane, with conjugates, of 2 Re ghat_k ghat_l(-i(rho-1/2))."""
    if not zs: return np.zeros((22, 22))
    g = sp.ghat(np.array([-1j * (complex(b, t) - 0.5) for (b, t, m) in zs]))
    m = np.array([z[2] for z in zs], float)
    return 2 * ((g * m) @ g.T).real

def gen_eig(Q, A0):
    Lc = np.linalg.cholesky(A0); Li = np.linalg.inv(Lc)
    X = Li @ Q @ Li.T; X = (X + X.T) / 2
    return np.linalg.eigvalsh(X)

def inertia(ev, tol):
    return (int(np.sum(ev > tol)), int(np.sum(np.abs(ev) <= tol)), int(np.sum(ev < -tol)))

def sub(M, idx):
    return M[np.ix_(idx, idx)]
