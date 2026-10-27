# pcore.py -- exp_positive engine (float64 numpy; mpmath spot checks in pcheck_mp.py). Builds on l5core.py (exp_link5, copied
# unchanged): spans, dual-free pieces, generalised eigenvalues.
# New here: (1) I_X[G] by FFT along Re w = X for any normalised Dirichlet series 1 + sum r_j e^{-w lr_j};
# (2) comb_S from the level's own log-derivative coefficients (any support); (3) Q^(X) = arch_p - comb_S - log N1 A0 - I_X[G_D]
# (= sum over the zeros of Lambda_S with Re s > 2 - X, all heights); (4) the I5 (ideal-count) series; (5) rows for any level.
import math, json, os
import numpy as np
from l5core import Span, dualfree_pieces, gen_eig, inertia, sub, SPANS, zero_form, lam_eta, INTAKE, RC, BR, FIXCELL

HERE = os.path.dirname(os.path.abspath(__file__))
EXT5003 = os.path.join(HERE, "../exp_link5/rows_ext_5003_20000.npz")   # 410000 also exists; 20000 suffices for X >= 3.5

def rK(m):
    if m <= 0: return 0
    s = 0
    for d in range(1, int(math.isqrt(m)) + 1):
        if m % d == 0:
            for dd in {d, m // d}:
                s += (0 if dd % 3 == 0 else (1 if dd % 3 == 1 else -1))
    return s

def load_rows(p, ext=True):
    """S (eta row), D (dual, eta), from the cache (5003 extended to 410000 by exp_link5), else rows_<p>.npz built here."""
    if p == 5003 and ext:
        Z = np.load(EXT5003); S = Z["G11"].real.copy(); D = Z["D_r1"].real.copy()
    elif p in FIXCELL:
        Z = np.load(BR + "rows_%d.npz" % p); S = Z["G"][1][1].real.copy(); D = Z["D_f%d_r1" % FIXCELL[p]].real.copy()
    else:
        Z = np.load(os.path.join(HERE, "rows_%d.npz" % p)); S = Z["S"].copy(); D = Z["D"].copy()
    S[0] = 0; D[0] = 0
    return S, D

def series_from_row(D, p=None, i5=False):
    """normalised dual series: N1 = first n with D(n) != 0; returns N1, lr = log(n/N1), r = D(n)/D(N1) for n > N1."""
    D = D.copy()
    if i5:
        n = np.arange(len(D)); D[108 * n >= 2 * p] = 0
    nz = np.nonzero(D)[0]; N1 = int(nz[0]); nz = nz[nz > N1]
    return N1, np.log(nz / N1), D[nz] / D[N1]

def i5_row(p, nmax):
    N0 = p // 108 + 1; D = np.zeros(nmax + 1)
    for n in range(N0, nmax + 1):
        if 108 * n < 2 * p: D[n] = 2 * rK(108 * n - p)
    return D

def logderiv_coeffs(a, M):
    """c(n), n <= M, of -F'/F for F = sum a(n) n^-s / a(1)."""
    c = np.zeros(M + 1); acc = np.zeros(M + 1); lg = np.log(np.maximum(np.arange(M + 1), 1))
    for n in range(1, M + 1):
        c[n] = (a[n] * lg[n] - acc[n]) / a[1]
        if c[n] != 0.0 and 2 * n <= M:
            k = M // n; acc[2 * n::n][:k - 1] += c[n] * a[2:k + 1]
    return c

def comb_S(sp, S):
    """sum_{n < e^{2a}} c_S(n) n^{-1/2} A(log n); c_S the log-derivative coefficients of the level's own row."""
    L = 2 * sp.a; M = int(math.exp(L)) + 1
    assert M < len(S), "row too short for comb_S: need %d" % M
    c = logderiv_coeffs(S, M)
    out = np.zeros((22, 22))
    for n in range(2, M + 1):
        if c[n] == 0.0: continue
        t = math.log(n)
        if t >= L: continue
        out += c[n] / math.sqrt(n) * sp.corr(t)
    return out

def G_line(lr, r, X, taus, eps=1e-12, B=64):
    """G(w) = -(d/dw) log(1 + sum r e^{-w lr}) at w = X + i tau (tau uniform). Terms dropped where sum |r| e^{-X lr} <= eps."""
    wgt = np.abs(r) * np.exp(-X * lr); tail = np.cumsum(wgt[::-1])[::-1]
    ok = np.nonzero(tail > eps)[0]; n = int(ok[-1]) + 1 if len(ok) else 1
    lr = lr[:n]; r = r[:n]; dropped = float(tail[n]) if n < len(tail) else 0.0
    dt = taus[1] - taus[0]; m = len(taus)
    St = np.exp(-1j * np.outer(dt * np.arange(B), lr))
    num = np.empty(m, complex); den = np.empty(m, complex)
    a = r * np.exp(-X * lr)
    V0 = np.stack([lr * a, a], axis=1).astype(complex)
    for b0 in range(0, m, B):
        bb = min(B, m - b0)
        e0 = np.exp(-1j * taus[b0] * lr)
        R = St[:bb] @ (V0 * e0[:, None])
        num[b0:b0 + bb] = R[:, 0]; den[b0:b0 + bb] = 1 + R[:, 1]
    return num / den, dict(nterms=n, dropped=dropped, min_den=float(np.min(np.abs(den))))

def ghat_line(sp, X, DT=0.01, rel=1e-20):
    """scaled ghat_k(-tau + i(X - 3/2)) on tau = m DT', m < mt (FFT); true ghat = e^{(X-3/2) a} * returned."""
    Y = X - 1.5; a = sp.a; dx = sp.dx
    NF = 1 << int(math.ceil(math.log2(2 * math.pi / (DT * dx))))
    DTr = 2 * math.pi / (NF * dx)
    h = sp.G * np.exp(-Y * (sp.w + a))[None, :]
    F0 = np.fft.fft(h[0], NF)[:NF // 2]; mag = np.abs(F0) ** 2
    idx = np.nonzero(mag > rel * 1e-6 * mag.max())[0]; mt = int(idx[-1]) + 2
    out = [F0[:mt]]
    for k in range(1, 22):
        out.append(np.fft.fft(h[k], NF)[:mt])
    Gh = np.array(out)
    mag = np.max(np.abs(Gh), axis=0) ** 2
    idx = np.nonzero(mag > rel * mag.max())[0]; mt2 = int(idx[-1]) + 2
    Gh = Gh[:, :mt2]
    taus = DTr * np.arange(mt2)
    Gh = Gh * (dx * np.exp(1j * taus * a))[None, :]
    return taus, Gh, dict(NF=NF, DT=DTr, mt=mt2, tau_max=float(taus[-1]))

def I_X(sp, lr, r, X, DT=0.01):
    taus, Gh, info = ghat_line(sp, X, DT)
    Gw, ginfo = G_line(lr, r, X, taus)
    wq = np.full(len(taus), info['DT']); wq[0] /= 2
    sc = math.exp(2 * (X - 1.5) * sp.a) / math.pi
    I = sc * ((Gh * (wq * Gw)) @ Gh.T).real
    Mabs = sc * float(np.max((np.abs(Gh) * (wq * np.abs(Gw))) @ np.abs(Gh).T))
    info.update(ginfo); info['floor'] = 1e-15 * Mabs   # float rounding floor of I_X entries (heuristic: 1e-15 x the absolute integral)
    return I, info

class LevelForms:
    """dual-free pieces + comb_S for one level and one support a."""
    def __init__(self, p, a, S, D, MC=2 ** 13):
        self.p = p; self.a = a; self.sp = Span(a, MC)
        self.N0 = p // 108 + 1
        self.N1, self.lr, self.r = series_from_row(D)
        P = dualfree_pieces(self.sp, p, self.N0)
        self.P = P
        self.Qeta = P['arch108'] - 2 * P['comb_eta1']
        self.cS = comb_S(self.sp, S)
        self.base = P['arch108'] + math.log(p / 108) * P['A0'] + P['Gamma'] - self.cS - math.log(self.N1) * P['A0']
        self.A0 = P['A0']
    def QX(self, X, lr=None, r=None, DT=0.01):
        if lr is None: lr, r = self.lr, self.r
        I, info = I_X(self.sp, lr, r, X, DT)
        return self.base - I, info

def eig_span(Q, A0, spn):
    idx = SPANS[spn]
    return gen_eig(sub(Q, idx), sub(A0, idx))

def strip_and_eta(p):
    Zs = json.load(open(INTAKE + "/forward_zeros/zeros_%d.json" % p))
    strip = [(z["re"], z["im"], z["mult"]) for z in Zs["eta"]["zeros"]]
    Leta = json.load(open(INTAKE + "/joint_weil/lfun_zeros.json"))["zeros"]["L_eta"]
    return strip, Leta
