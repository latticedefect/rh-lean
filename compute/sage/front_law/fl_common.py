# fl_common.py -- shared code for exp_front_law (2026-10-26). numpy/mpmath only.
# eta row of the Brandt level p (D = -108): S(n) = <x_eta, B(n) x_eta>, D(n) its Fricke dual; theta_c(z) = sum c(n) e^{-lam n z},
# lam = 2 pi/sqrt p; Fricke theta_S(1/y) = +y^2 theta_D(y) (KAPPA = +1, fz_common); L(eta) = zeta_{Q(2^(1/3))}/zeta, conductor 108,
# root number +1, WEIGHT 1 (centre 1/2; Gamma_C), so theta_a(t) = sqrt(Nr) t^-1 sum_m a(m) e^{-lam m Nr/t}, Nr = p/108 (real).
# Edge theta g = theta_S - 6 theta_a;  E(s) = Lambda_S(s) - Phi(s) = int_0^oo g(t) t^{s-1} dt  (RH.CMStrip.F_sub_L_eq, rearranged),
# Phi(s) = 6 Gamma(s) (sqrt p/2 pi)^s L(eta, s).
import os, math, json
import numpy as np
import mpmath as mp
from scipy.special import loggamma
HERE = os.path.dirname(os.path.abspath(__file__))
SS = os.path.join(HERE, "..", "exp_sector_split")
NP = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz"
FIXCELL = {5003: 0, 20021: 2, 50021: 2}
OLD = (167, 1013, 5003, 20021, 50021)
NEW = (10007, 100019)

def load(p, fix=None):
    if p in (167, 1013):
        Z = np.load(os.path.join(SS, "rows_%d.npz" % p))
        S = Z["S"].astype(float).copy(); D = Z["D"].astype(float).copy(); a = Z["aeta"].astype(float).copy()
        G0 = Z["S0"].astype(float).copy() if "S0" in Z.files else None
        sig = None
    elif p in FIXCELL:
        Z = np.load(NP % p)
        S = Z["G"][1][1].real.copy(); D = Z["D_f%d_r1" % FIXCELL[p]].real.copy(); a = Z["aeta"].real.copy()
        G0 = Z["G"][0][0].real.copy(); sig = Z["sig"].copy()
    else:
        Z = np.load(os.path.join(HERE, "rows_%d.npz" % p))
        f = fix if fix is not None else json.load(open(os.path.join(HERE, "fix_%d.json" % p)))["fix"]
        S = Z["G"][1][1].real.copy(); D = Z["D_f%d_r1" % f].real.copy(); a = Z["aeta"].copy()
        G0 = Z["G"][0][0].real.copy(); sig = Z["sig"].copy()
    G0full = None if G0 is None else G0.copy()
    S[0] = 0; D[0] = 0
    N = p // 108
    return dict(p=p, row="eta", S=S, D=D, aeta=a, N=N, Nr=p / 108.0, NMAX=len(S) - 1, lam=2 * math.pi / math.sqrt(p),
                n0=int(np.nonzero(D)[0][0]), G0=G0full, sig=sig)

def _tsum(c, lam, z, idx):
    """sum_{n in idx} c[n] e^{-lam n z} for complex array z (all terms, chunked)."""
    z = np.atleast_1d(z)
    out = np.zeros(z.shape, complex)
    nn = idx.astype(float)
    CH = 4096
    for k in range(0, len(idx), CH):
        sl = slice(k, k + CH)
        out += np.exp(-lam * np.outer(z, nn[sl])) @ c[idx[sl]]
    return out

def g_edge(d, z, tol=1e-30):
    """edge theta g(z) = theta_S(z) - 6 theta_a(z), Re z > 0. |z| >= 1: S side, sum over n >= n0 of (S - 6a)(n) e^{-lam n z}
    (the window cancels exactly); |z| < 1: z^-2 theta_D(1/z) - 6 sqrt(Nr) z^-1 sum_m a(m) e^{-lam m Nr/z}."""
    z = np.atleast_1d(np.asarray(z, complex)); lam = d["lam"]; out = np.zeros(z.shape, complex)
    big = np.abs(z) >= 1
    cdiff = d["S"] - 6 * d["aeta"]; cdiff[:d["n0"]] = 0.0
    if big.any():
        zb = z[big]; x = zb.real.min()
        nmax = int(min(d["NMAX"], math.ceil((math.log(1e4 * max(1, np.abs(cdiff).max())) - math.log(tol)) / (lam * x)) + 1))
        if nmax >= d["NMAX"]: raise RuntimeError("g_edge: S side needs n > NMAX (Re z = %.3g)" % x)
        idx = np.nonzero(cdiff[:nmax + 1])[0]
        out[big] = _tsum(cdiff, lam, zb, idx)
    sm = ~big
    if sm.any():
        y = 1.0 / z[sm]; x = y.real.min()
        nmax = int(math.ceil((math.log(1e4 * max(1, np.abs(d["D"]).max())) - math.log(tol)) / (lam * x)) + 1)
        if nmax >= d["NMAX"]: raise RuntimeError("g_edge: D side needs n > NMAX (Re 1/z = %.3g)" % x)
        idx = np.nonzero(d["D"][:nmax + 1])[0]
        tD = _tsum(d["D"], lam, y, idx)
        mmax = int(math.ceil(nmax / d["Nr"])) + 2
        am = d["aeta"][:mmax + 1].copy(); am[0] = 0
        idm = np.nonzero(am)[0]
        tA = np.zeros(y.shape, complex)
        for m in idm:
            tA += am[m] * np.exp(-lam * m * d["Nr"] * y)
        out[sm] = z[sm] ** -2 * tD - 6 * math.sqrt(d["Nr"]) * z[sm] ** -1 * tA
    return out

def gl_panels(u0, u1, h, npt=20):
    x, w = np.polynomial.legendre.leggauss(npt)
    m = max(1, int(math.ceil((u1 - u0) / h)))
    e = np.linspace(u0, u1, m + 1); a = e[:-1, None]; b = e[1:, None]
    return (0.5 * (b - a) * x + 0.5 * (a + b)).ravel(), (0.5 * (b - a) * w).ravel()

class EdgeMellin:
    """E(s) = e^{i alpha s} int_0^oo g(r e^{i alpha}) r^{s-1} dr (contour rotated by alpha)."""
    def __init__(self, d, alpha, tmax=42.0, smax=3.0, smin=-1.0, tol=1e-30):
        lam = d["lam"]; ca = math.cos(alpha)
        # g ~ e^{-lam n0 r cos a} (r large), ~ e^{-lam N cos a / r} (r small)
        rhi = 1.0
        while lam * d["n0"] * rhi * ca - smax * math.log(rhi) < 80: rhi *= 1.2
        rlo = 1.0
        while lam * d["N"] * ca / rlo + smin * math.log(rlo) < 80: rlo /= 1.2
        omega = tmax + 40.0 * math.tan(alpha) + 40
        h = min(0.05, 6.0 / omega)
        self.u, w = gl_panels(math.log(rlo), math.log(rhi), h, 20)
        self.alpha = alpha
        self.gw = w * g_edge(d, np.exp(self.u + 1j * alpha), tol=tol)
    def E(self, s):
        s = np.atleast_1d(np.asarray(s, complex))
        return np.exp(1j * self.alpha * s) * (np.exp(np.outer(s, self.u)) @ self.gw)

def band_alpha(thi):
    return math.pi / 2 - min(math.pi / 2, 8.0 / max(thi, 1e-9))

def E_line(d, tt, sigma=1.0, bands=None):
    tt = np.asarray(tt, float); out = np.zeros(len(tt), complex)
    if bands is None: bands = [(0, 5), (5, 10), (10, 15), (15, 20), (20, 25), (25, 30), (30, 35), (35, 42)]
    for lo, hi in bands:
        m = (tt >= lo) & (tt < hi)
        if not m.any(): continue
        em = EdgeMellin(d, band_alpha(hi), tmax=hi)
        out[m] = em.E(sigma + 1j * tt[m])
    return out

LETA = None
def leta():
    global LETA
    if LETA is None:
        Z = np.load(os.path.join(SS, "leta.npz")); LETA = dict(t=Z["t"], L1=Z["L1"], gam=Z["gam"])
    return LETA

def phi_line(p, tt=None):
    """Phi(1+it) = 6 Gamma(1+it)(sqrt p/2pi)^{1+it} L(eta,1+it) on the PARI grid (or interpolated to tt)."""
    L = leta(); t = L["t"]
    Ph = 6 * np.exp(loggamma(1 + 1j * t) + (1 + 1j * t) * math.log(math.sqrt(p) / (2 * math.pi))) * L["L1"]
    if tt is None: return t, Ph
    from scipy.interpolate import CubicSpline
    re = CubicSpline(t, Ph.real)(tt); im = CubicSpline(t, Ph.imag)(tt)
    return tt, re + 1j * im

def lean_E_mp(d, s, dps=None):
    """The Lean three-piece form (F_sub_L_eq times 6 X^s Gamma(s)), mpmath, incomplete Gamma:
    E = sum_{n>=n0} (S-6a)(n) (lam n)^-s Gamma(s, lam n) + sum_n D(n) (lam n)^{s-2} Gamma(2-s, lam n)
        - 6 sqrt(Nr) sum_m a(m) (lam m Nr)^{s-1} Gamma(1-s, lam m Nr)   [the last = 6 int_0^1 theta_a t^{s-1} dt]"""
    s = mp.mpc(s)
    if dps is None: dps = int(30 + abs(float(s.imag)) * math.pi / 2 / math.log(10))
    with mp.workdps(dps):
        lam = 2 * mp.pi / mp.sqrt(d["p"]); Nr = mp.mpf(d["p"]) / 108
        tot = mp.mpc(0); tol = mp.mpf(10) ** (-dps) * mp.exp(-mp.pi * abs(s.imag) / 2)
        cd = d["S"] - 6 * d["aeta"]
        for n in range(d["n0"], d["NMAX"]):
            x = lam * n
            if cd[n] != 0: tot += mp.mpf(float(cd[n])) * x ** (-s) * mp.gammainc(s, x)
            if d["D"][n] != 0: tot += mp.mpf(float(d["D"][n])) * x ** (s - 2) * mp.gammainc(2 - s, x)
            if x > 3 * abs(s) + 10 and mp.exp(-x) * 1e6 * n < tol: break
        else:
            raise RuntimeError("lean_E_mp: NMAX too small")
        for m in range(1, len(d["aeta"])):
            if d["aeta"][m] == 0: continue
            x = lam * m * Nr
            tot -= 6 * mp.sqrt(Nr) * mp.mpf(float(d["aeta"][m])) * x ** (s - 1) * mp.gammainc(1 - s, x)
            if x > 3 * abs(s) + 10 and mp.exp(-x) * 1e6 * m < tol: break
        return complex(tot)
