# oscore.py -- h88_os engine: Osterwalder-Seiler form of the level's explicit-formula functional with theta = W (w -> -w).
# Reuses (imports, unchanged) link5's l5core.py and positive_chase's pcore.py from the repository; float64 numpy.
# Convention (derivation.md): the engine value C_ij = W(L_i * L_j) (convolution) on the augmented list
# L = [g_0..g_{M-1}, theta g_0..theta g_{M-1}], g_k one-sided on (0, a).
#   t-terms: W_t(L_i * L_j) = int kappa(t) corr(theta L_i, L_j)(t) dt  -> row-permuted correlation matrices;
#   spectral terms (I_X, zero sums): ghat_i(z) ghat_j(z) as pcore/l5core.
# Weil's form B(L_i, L_j) = C[i, theta(j)]; Q^OS = (C[:M,:M] + C[M:,M:])/2 (Hankel form in the even part of kappa).
import sys, os, math, json
import numpy as np
REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../.."))
sys.path[:0] = [os.path.join(REPO, "compute/sage/link5"), os.path.join(REPO, "compute/sage/positive_chase")]
from l5core import Sx, gl, lam_eta, BR, FIXCELL
from pcore import series_from_row, logderiv_coeffs, G_line
SCR = "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad"

def rows(p):
    """positive_chase's row files, read in place (sha256 checked in RUN.md)."""
    if p == 5003:
        Z = np.load(SCR + "/exp_link5/rows_ext_5003_410000.npz"); S = Z["G11"].real.copy(); D = Z["D_r1"].real.copy()
    elif p == 20021:
        Z = np.load(SCR + "/exp_positive/ext20021/rows_20021.npz"); S = Z["S"].copy(); D = Z["D"].copy()
    elif p == 50021:
        Z = np.load(SCR + "/exp_positive/ext50021/rows_50021.npz"); S = Z["S"].copy(); D = Z["D"].copy()
    else:
        Z = np.load(SCR + "/exp_positive/rows_%d.npz" % p); S = Z["S"].copy(); D = Z["D"].copy()
    S[0] = 0; D[0] = 0
    return S, D

NAMES1 = ['cos%d' % k for k in range(16)] + ['site%d' % j for j in range(6)]
OSSPANS = {'oscos': list(range(16)), 'ossites': list(range(16, 22))}
M = 22; NF = 2 * M
PERM = np.array(list(range(M, NF)) + list(range(M)))

class OSSpan:
    def __init__(self, a, MC=2 ** 13):
        self.a = a; self.delta = min(a / 4, 0.25); self.MC = MC
        self.w = np.linspace(-a, a, MC + 1); self.dx = self.w[1] - self.w[0]
        self.wt = np.full(MC + 1, self.dx); self.wt[0] = self.wt[-1] = self.dx / 2
        self.G = self.f(self.w)
        self.A0 = self.corr(0.0)
    def one(self, w):
        a = self.a; d = self.delta
        b = Sx(w / d) * Sx((a - w) / d)
        out = [np.cos(math.pi * k * w / a) * b for k in range(16)]
        # 'ossites' (replaces the registered 'osmix' after the 5003 f8 test: osmix's 1, e^{w/2}, e^{-w/2}, w - a/2 are nearly
        # dependent on short intervals, Gram condition ~1e8, rank-one terms showed +-1e-7 noise): six Gaussian 'site'
        # functions centred at a(j + 1/2)/6, width a/10, times the bump.
        out += [np.exp(-(w - a * (j + 0.5) / 6) ** 2 / (2 * (a / 10) ** 2)) * b for j in range(6)]
        return np.array(out)
    def f(self, w):
        return np.vstack([self.one(w), self.one(-w)])
    def corr(self, t):
        return (self.G * self.wt) @ self.f(self.w + t).T
    def corr_sym(self, t):
        return 0.5 * (self.corr(t) + self.corr(-t))
    def ghat(self, z):
        z = np.atleast_1d(np.asarray(z, complex)); out = np.zeros((NF, len(z)), complex)
        for i in range(0, len(z), 256):
            E = np.exp(1j * np.outer(self.w, z[i:i + 256])) * self.wt[:, None]
            out[:, i:i + 256] = self.G @ E
        return out

def tterm(Mcorr):
    """correlation-convention matrix -> C-convention (rows theta-permuted)."""
    return Mcorr[PERM, :]

def pieces(sp, p, nGL=600):
    """t-term pieces in C convention. arch108 (regularised, = l5core's for even functions), archK (its nonlocal part
    -int (A(t)+A(-t)) K: finite only on the OS blocks), Gamma, A0, comb_eta (both sides)."""
    import mpmath as mpm
    L = 2 * sp.a
    t, wt = gl(nGL, 0.0, L)
    K = np.exp(-t / 2) / (1 - np.exp(-t))
    A0 = sp.A0; I108 = np.zeros((NF, NF)); Gam = np.zeros((NF, NF)); archK = np.zeros((NF, NF))
    for ti, wi, Ki in zip(t, wt, K):
        As = sp.corr_sym(ti)
        I108 += wi * (A0 - As) * Ki
        archK += -2 * wi * As * Ki
        Gam += wi * As * math.exp(-ti / 2)
    c108 = float(mpm.log(mpm.mpf(108) / (4 * mpm.pi ** 2)) + 2 * mpm.digamma(mpm.mpf(1) / 2))
    tail = float(mpm.nsum(lambda k: mpm.exp(-(mpm.mpf(1) / 2 + k) * L) / (mpm.mpf(1) / 2 + k), [0, mpm.inf]))
    arch108 = A0 * (c108 + 2 * tail) + 2 * I108
    le = lam_eta(int(math.exp(L)) + 1)
    comb = np.zeros((NF, NF))
    for n, v in le.items():
        tn = math.log(n)
        if tn >= L: continue
        comb += v / math.sqrt(n) * 2 * sp.corr_sym(tn)
    P = dict(A0=A0, arch108=arch108, archK=archK, Gamma=Gam, comb_eta2=comb)
    return {k: tterm(v) for k, v in P.items()}

def comb_S(sp, S, per_n=False):
    """sum_{n < e^{2a}} c_S(n) n^{-1/2} corr(log n) (one-sided, t = +log n), C convention."""
    L = 2 * sp.a; Mx = int(math.exp(L)) + 1
    assert Mx < len(S)
    c = logderiv_coeffs(S, Mx)
    out = np.zeros((NF, NF)); terms = {}
    for n in range(2, Mx + 1):
        if c[n] == 0.0: continue
        t = math.log(n)
        if t >= L: continue
        T = tterm(c[n] / math.sqrt(n) * sp.corr(t))
        out += T
        if per_n: terms[n] = (float(c[n]), T)
    return (out, terms) if per_n else out

def ghat_line(sp, X, DT=0.01, rel=1e-20):
    """pcore.ghat_line for NF functions (scaled ghat_k(-tau + i(X - 3/2)))."""
    Y = X - 1.5; a = sp.a; dx = sp.dx
    NFFT = 1 << int(math.ceil(math.log2(2 * math.pi / (DT * dx))))
    DTr = 2 * math.pi / (NFFT * dx)
    h = sp.G * np.exp(-Y * (sp.w + a))[None, :]
    F = [np.fft.fft(h[k], NFFT)[:NFFT // 2] for k in range(NF)]
    Gh = np.array(F)
    mag = np.max(np.abs(Gh), axis=0) ** 2
    idx = np.nonzero(mag > rel * mag.max())[0]; mt2 = int(idx[-1]) + 2
    Gh = Gh[:, :mt2]
    taus = DTr * np.arange(mt2)
    Gh = Gh * (dx * np.exp(1j * taus * a))[None, :]
    return taus, Gh, dict(NF=NFFT, DT=DTr, mt=mt2, tau_max=float(taus[-1]))

def I_X(sp, lr, r, X, DT=0.01, line=None):
    taus, Gh, info = line if line is not None else ghat_line(sp, X, DT)
    info = dict(info)
    Gw, ginfo = G_line(lr, r, X, taus)
    wq = np.full(len(taus), info['DT']); wq[0] /= 2
    sc = math.exp(2 * (X - 1.5) * sp.a) / math.pi
    I = sc * ((Gh * (wq * Gw)) @ Gh.T).real
    Mabs = sc * (np.abs(Gh) * (wq * np.abs(Gw))) @ np.abs(Gh).T
    info.update(ginfo); info['floor_os'] = 1e-15 * float(max(np.max(Mabs[:M, :M]), np.max(Mabs[M:, M:])))
    info['floor_all'] = 1e-15 * float(np.max(Mabs))
    return I, info

def os_block(C):
    return 0.5 * (C[:M, :M] + C[M:, M:])
def os_plus(C): return C[:M, :M]
def os_minus(C): return C[M:, M:]
def weil_block(C):
    B = C[:M, M:]       # B(g_k, g_l) = C[k, theta(l)]
    return 0.5 * (B + B.T)
def theta_defect(C):
    """|B(theta f, theta h) - B(f, h)| on the one-sided functions: C[M+k, l] vs C[k, M+l]."""
    return float(np.max(np.abs(C[M:, :M] - C[:M, M:])))

def geneig(Q, G, idx):
    Qs = Q[np.ix_(idx, idx)]; Gs = G[np.ix_(idx, idx)]
    Lc = np.linalg.cholesky(Gs); Li = np.linalg.inv(Lc)
    Xm = Li @ Qs @ Li.T; Xm = (Xm + Xm.T) / 2
    return np.linalg.eigvalsh(Xm)

def inertia(ev, tol):
    tol = np.broadcast_to(tol, ev.shape)
    return (int(np.sum(ev > tol)), int(np.sum(np.abs(ev) <= tol)), int(np.sum(ev < -tol)))
