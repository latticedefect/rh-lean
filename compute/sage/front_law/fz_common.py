# Shared code for forward_zeros (2026-10-24). Pure numpy/mpmath; imported by the fz_*.py / fz_*.sage scripts.
#
# Rows (D = -108, Brandt level p): "eta" (= eta-bar exactly at these levels, see RESULTS.md), "triv" (trivial row,
# photon part removed). Coefficients from ../brandt_rows/rows_<p>.npz:
#   eta : S(n) = G[1][1](n) (photon weight 0, so S^c = S),  D(n) = D_f{f}_r1(n), f = Frobenius-fixed cell chosen
#         by A-independence in rows_afe.sage (f = 0, 2, 2 at p = 5003, 20021, 50021)
#   triv: S(n) = cusp[0](n) = G_0(n) - 216 sigma'(n)/(p-1), n >= 1 (constant term 0); D = S (W fixes P_0 and photon)
# Theta: theta_X(z) = sum_n X(n) exp(-2 pi n z / sqrt p), Re z > 0.
# Fricke (measured in fz_theta.py): theta_S(1/y) = KAPPA * y^2 * theta_D(y), KAPPA = +1 (= -eps, eps = -1 of
# rows_afe.sage's Lambda = Ssum - eps*Dsum).
# Completed function: Lambda(s) = int_0^oo theta_S(t) t^(s-1) dt = Gamma(s) (sqrt p/2pi)^s Sp(s), Sp = sum S(n) n^-s.
# Rotated split ("QR"): for 0 <= alpha < pi/2 and split radius A,
#   Lambda(s) = e^{i alpha s} int_A^oo theta_S(r e^{i alpha}) r^(s-1) dr
#             + KAPPA e^{-i alpha (2-s)} int_{1/A}^oo theta_D(r e^{-i alpha}) r^(1-s) dr,
# which is rows_afe.sage's Ssum(s; A e^{i alpha}) - eps Dsum(s; A e^{i alpha}) (incomplete-Gamma split with complex
# split point), evaluated by Gauss-Legendre panels in u = log r. alpha -> pi/2 removes the e^{-pi|t|/2} cancellation.
import math, json, os
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
ROWS = os.path.join(HERE, "..", "brandt_rows")
KAPPA = 1.0
FIXCELL = {5003: 0, 20021: 2, 50021: 2}
LEVELS = (5003, 20021, 50021)


def load(p, row):
    Z = np.load(os.path.join(ROWS, "rows_%d.npz" % p))
    N = int(Z["window"]); NMAX = int(Z["NMAX"])
    if row == "eta":
        S = Z["G"][1][1].real.copy()
        D = Z["D_f%d_r1" % FIXCELL[p]].real.copy()
        assert np.max(np.abs(Z["D_f%d_r1" % FIXCELL[p]].imag)) == 0
    elif row == "etabar":
        S = Z["G"][2][2].real.copy()
        D = Z["D_f%d_r2" % FIXCELL[p]].real.copy()
    elif row == "triv":
        G0 = np.round(Z["G"][0][0].real); sg = np.round(Z["sig"])        # exact integers
        S = G0 - 216.0 * sg / (p - 1); S[0] = 0.0                         # = cusp[0] to 2e-13, recomputed
        D = S.copy()
        extra = dict(G0=G0, sig=sg)
    else:
        raise ValueError(row)
    S[0] = 0.0; D[0] = 0.0
    out = dict(p=p, row=row, N=N, NMAX=NMAX, S=S, D=D, aeta=Z["aeta"].copy(), dn=Z["dn"].copy())
    if row == "triv": out.update(extra)
    return out


def theta(c, p, z, tol=1e-22):
    """theta_c(z) = sum_{n>=1} c_n exp(-2 pi n z/sqrt p) for an array z (complex, Re z > 0), float64."""
    z = np.atleast_1d(np.asarray(z, dtype=complex))
    sq = math.sqrt(p)
    nz = np.nonzero(c)[0]
    cmax = np.max(np.abs(c))
    out = np.zeros(z.shape, dtype=complex)
    x = z.real
    need = np.ceil((math.log(cmax) - math.log(tol)) * sq / (2 * math.pi * x)).astype(np.int64) + 1
    if np.any(need > len(c) - 1):
        raise RuntimeError("theta: need n up to %d > NMAX %d (min Re z = %.4g)" % (need.max(), len(c) - 1, x.min()))
    order = np.argsort(need)
    CH = 256
    for k in range(0, len(order), CH):
        idx = order[k:k + CH]
        nm = need[idx].max()
        sel = nz[nz <= nm]
        E = np.exp(np.outer(-2 * math.pi * z[idx] / sq, sel.astype(float)))
        out[idx] = E @ c[sel]
    return out


def theta_log(c, p, y):
    """For real y > 0 (array): (sign, log|theta|, theta'/theta, theta''/theta, cond) with the leading exponential
    factored out (no underflow); cond = sum |c_n| e^{-lam n y} / |theta| (cancellation factor of the sum)."""
    y = np.atleast_1d(np.asarray(y, dtype=float))
    sq = math.sqrt(p)
    nz = np.nonzero(c)[0]
    n0 = nz[0]
    lam = 2 * math.pi / sq
    cmax = np.max(np.abs(c))
    need = np.ceil((math.log(cmax / abs(c[n0])) + 50.0) / (lam * y)).astype(np.int64) + n0 + 1
    if np.any(need > len(c) - 1):
        raise RuntimeError("theta_log: n up to %d > NMAX" % need.max())
    T0 = np.zeros_like(y); T1 = np.zeros_like(y); T2 = np.zeros_like(y); TA = np.zeros_like(y)
    order = np.argsort(need); CH = 256
    for k in range(0, len(order), CH):
        idx = order[k:k + CH]
        nm = need[idx].max()
        sel = nz[nz <= nm]
        nn = sel.astype(float)
        E = np.exp(-lam * np.outer(y[idx], nn - n0))       # <= 1
        T0[idx] = E @ c[sel]
        T1[idx] = E @ (c[sel] * (-lam * nn))
        T2[idx] = E @ (c[sel] * (lam * nn) ** 2)
        TA[idx] = E @ np.abs(c[sel])
    sign = np.sign(T0)
    logabs = -lam * n0 * y + np.log(np.abs(T0))
    return sign, logabs, T1 / T0, T2 / T0, TA / np.abs(T0)


def theta_S_real(d, t, tlo=0.2, thi=8.0, return_cond=False):
    """theta_S(t), real t > 0: sign, log|theta|, (log theta)', (log theta)''. Direct sum (S side) or Fricke
    theta_S(t) = KAPPA t^-2 theta_D(1/t) (D side); on [tlo, thi] both are computed and the better-conditioned one
    is used (the eta rows' S side cancels heavily near t = 1, their D side does not)."""
    p = d["p"]; t = np.atleast_1d(np.asarray(t, dtype=float))
    n = len(t)
    def side_S(tt):
        s_, L, r1, r2, cd = theta_log(d["S"], p, tt)
        return s_, L, r1, r2 - r1 ** 2, cd
    def side_D(tt):
        y = 1.0 / tt
        s_, L, r1, r2, cd = theta_log(d["D"], p, y)
        gl1 = -tt ** -2 * r1
        gl2 = 2 * tt ** -3 * r1 + tt ** -4 * r2 - gl1 ** 2
        return np.sign(KAPPA) * s_, math.log(abs(KAPPA)) - 2 * np.log(tt) + L, -2.0 / tt + gl1, 2.0 / tt ** 2 + gl2, cd
    out = [np.zeros(n) for _ in range(5)]
    mS = t > thi; mD = t < tlo; mB = ~(mS | mD)
    if mS.any():
        for o, v in zip(out, side_S(t[mS])): o[mS] = v
    if mD.any():
        for o, v in zip(out, side_D(t[mD])): o[mD] = v
    if mB.any():
        a = side_S(t[mB]); b = side_D(t[mB])
        useS = a[4] <= b[4]
        for o, va, vb in zip(out, a, b): o[mB] = np.where(useS, va, vb)
    return tuple(out) if return_cond else tuple(out[:4])


def gl_panels(u0, u1, h, npt=20):
    x, w = np.polynomial.legendre.leggauss(npt)
    m = max(1, int(math.ceil((u1 - u0) / h)))
    edges = np.linspace(u0, u1, m + 1)
    a = edges[:-1, None]; b = edges[1:, None]
    U = (0.5 * (b - a) * x[None, :] + 0.5 * (a + b)).ravel()
    W = (0.5 * (b - a) * w[None, :]).ravel()
    return U, W


class QR:
    """Rotated split Mellin integral for one row at one level, one angle alpha, split radius A."""

    def __init__(self, d, alpha, A=1.0, tmax=42.0, smax=3.2, smin=-1.2, tol=1e-21, npt=20):
        p = d["p"]; sq = math.sqrt(p)
        self.p, self.alpha, self.A = p, alpha, A
        ca, sa = math.cos(alpha), math.sin(alpha)
        cmax = max(np.max(np.abs(d["S"])), np.max(np.abs(d["D"])))
        # tail: integrand ~ cmax * r^(smax) * exp(-2 pi r cos(alpha)/sqrt p) (n = 1 term dominates the tail)
        def rmax(r0, pw):
            r = r0
            for _ in range(60):
                r = (math.log(cmax) - math.log(tol) + pw * math.log(max(r, 1.0)) + 5) * sq / (2 * math.pi * ca)
            return max(r, 2 * r0)
        omega = 46.0 * (sa / ca) + tmax + 60.0
        h = min(0.05, 8.0 / omega)
        self.uS, wS = gl_panels(math.log(A), math.log(rmax(A, smax)), h, npt)
        self.uD, wD = gl_panels(math.log(1.0 / A), math.log(rmax(1.0 / A, 2.0 - smin)), h, npt)
        e = complex(ca, sa)
        self.gS = wS * theta(d["S"], p, np.exp(self.uS) * e, tol=1e-24)
        self.gD = wD * theta(d["D"], p, np.exp(self.uD) * np.conj(e), tol=1e-24)
        self.nodes = len(self.uS) + len(self.uD)

    def lam(self, s):
        s = np.atleast_1d(np.asarray(s, dtype=complex))
        I1 = np.exp(np.outer(s, self.uS)) @ self.gS
        I2 = np.exp(np.outer(2.0 - s, self.uD)) @ self.gD
        a = self.alpha
        return np.exp(1j * a * s) * I1 + KAPPA * np.exp(-1j * a * (2.0 - s)) * I2

    def lam_d(self, s):
        """Lambda and Lambda' at points s."""
        s = np.atleast_1d(np.asarray(s, dtype=complex))
        E1 = np.exp(np.outer(s, self.uS)); E2 = np.exp(np.outer(2.0 - s, self.uD))
        I1 = E1 @ self.gS; I1d = E1 @ (self.gS * self.uS)
        I2 = E2 @ self.gD; I2d = -(E2 @ (self.gD * self.uD))
        a = self.alpha
        f1 = np.exp(1j * a * s); f2 = KAPPA * np.exp(-1j * a * (2.0 - s))
        return f1 * I1 + f2 * I2, f1 * (1j * a * I1 + I1d) + f2 * (1j * a * I2 + I2d)

    def lam_d2(self, s):
        """Lambda, Lambda', Lambda'' at points s."""
        s = np.atleast_1d(np.asarray(s, dtype=complex))
        E1 = np.exp(np.outer(s, self.uS)); E2 = np.exp(np.outer(2.0 - s, self.uD))
        I1 = E1 @ self.gS; I1d = E1 @ (self.gS * self.uS); I1dd = E1 @ (self.gS * self.uS ** 2)
        I2 = E2 @ self.gD; I2d = -(E2 @ (self.gD * self.uD)); I2dd = E2 @ (self.gD * self.uD ** 2)
        a = self.alpha
        f1 = np.exp(1j * a * s); f2 = KAPPA * np.exp(-1j * a * (2.0 - s))
        L0 = f1 * I1 + f2 * I2
        L1 = f1 * (1j * a * I1 + I1d) + f2 * (1j * a * I2 + I2d)
        L2 = f1 * (-a * a * I1 + 2j * a * I1d + I1dd) + f2 * (-a * a * I2 + 2j * a * I2d + I2dd)
        return L0, L1, L2

    def lam_grid(self, sig, tt):
        """Lambda on the grid sig (rows) x tt (cols), separable: exp(s u) = exp(sig u) exp(i t u)."""
        sig = np.asarray(sig, float); tt = np.asarray(tt, float)
        A1 = np.exp(np.outer(sig, self.uS)) * self.gS[None, :]
        B1 = np.exp(1j * np.outer(self.uS, tt))
        A2 = np.exp(np.outer(2.0 - sig, self.uD)) * self.gD[None, :]
        B2 = np.exp(-1j * np.outer(self.uD, tt))
        a = self.alpha
        S = sig[:, None] + 1j * tt[None, :]
        return np.exp(1j * a * S) * (A1 @ B1) + KAPPA * np.exp(-1j * a * (2.0 - S)) * (A2 @ B2)


def band_alpha(thi):
    """Rotation for a band whose top height is thi: delta = pi/2 - alpha = min(pi/2, 8/thi)."""
    delta = min(math.pi / 2, 8.0 / max(thi, 1e-9))
    return math.pi / 2 - delta


def lam_mp(d, s, A=1.0, dps=None):
    """rows_afe.sage's exact split (real A, incomplete Gamma, mpmath): Ssum - eps*Dsum with eps = -KAPPA."""
    s = mp.mpc(s)
    if dps is None:
        dps = int(25 + abs(float(s.imag)) * math.pi / 2 / math.log(10))
    with mp.workdps(dps):
        p = d["p"]; sq = mp.sqrt(p); A = mp.mpf(A); s = mp.mpc(s)
        tol = mp.mpf(10) ** (-dps + 2) * mp.exp(-mp.pi * abs(s.imag) / 2)
        S, D = d["S"], d["D"]
        if d["row"] == "triv":     # exact rationals: float64 coefficient noise is amplified by e^{pi|t|/2} here
            G0, sg = d["G0"], d["sig"]
            cS = lambda n: mp.mpf(int(G0[n])) - 216 * mp.mpf(int(sg[n])) / (p - 1)
        else:
            cS = lambda n: mp.mpf(float(S[n]))
        cD = cS if d["row"] == "triv" else (lambda n: mp.mpf(float(D[n])))
        tot = mp.mpc(0)
        n = 0; doneS = doneD = False
        while not (doneS and doneD):
            n += 1
            if n >= len(S):
                raise RuntimeError("lam_mp: NMAX too small")
            if not doneS:
                uS = 2 * mp.pi * n * A / sq
                w = (sq / (2 * mp.pi * n)) ** s * mp.gammainc(s, uS)
                if S[n] != 0: tot += cS(n) * w
                if uS > 3 * abs(s) + 10 and abs(w) * 1e4 * math.sqrt(n) < tol: doneS = True
            if not doneD:
                uD = 2 * mp.pi * n / (A * sq)
                w = (sq / (2 * mp.pi * n)) ** (2 - s) * mp.gammainc(2 - s, uD)
                if D[n] != 0: tot += KAPPA * cD(n) * w
                if uD > 3 * abs(2 - s) + 10 and abs(w) * 1e4 * math.sqrt(n) < tol: doneD = True
        return complex(tot)


def gamma_fac(p, s):
    """Gamma(s) (sqrt p / 2 pi)^s, via scipy loggamma (vectorized)."""
    from scipy.special import loggamma
    s = np.asarray(s, dtype=complex)
    return np.exp(loggamma(s) + s * math.log(math.sqrt(p) / (2 * math.pi)))
