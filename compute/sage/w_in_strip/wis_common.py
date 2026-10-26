# wis_common.py -- E+(s), E-(s) from the ball-arithmetic node values of wis_nodes.sage (float64 quadrature on rotated rays),
# plus mpmath references: the Lean three-piece form at s and 2 - s, and the incomplete-Gamma closed form of E+-.
import math, numpy as np, mpmath as mp

class Epm:
    def __init__(self, path):
        Z = np.load(path)
        self.p = int(Z["p"]); self.X = float(Z["X"]); self.bands = [tuple(b) for b in Z["bands"]]
        self.B = []
        for k in range(len(self.bands)):
            self.B.append(dict(v=Z["b%d_v" % k], a=float(Z["b%d_alpha" % k]), gp=Z["b%d_gp" % k], gm=Z["b%d_gm" % k]))
    def band(self, t):
        for k, (lo, hi) in enumerate(self.bands):
            if lo <= t < hi: return k
        return len(self.bands) - 1
    def at(self, s, k=None, deriv=False):
        """(E+, E-) at complex points s (t >= 0), band per point unless k is given; with deriv also (E+', E-')."""
        s = np.atleast_1d(np.asarray(s, complex)); P = np.zeros(len(s), complex); M = np.zeros(len(s), complex)
        dP = np.zeros(len(s), complex); dM = np.zeros(len(s), complex)
        ks = np.array([self.band(x.imag) if k is None else k for x in s])
        for kk in set(ks.tolist()):
            m = ks == kk; b = self.B[kk]; ss = s[m]
            Ex = np.exp(np.outer(ss, b["v"])); f = np.exp(1j * b["a"] * ss)
            P[m] = f * (Ex @ b["gp"]); M[m] = f * (Ex @ b["gm"])
            if deriv:
                dP[m] = f * (Ex @ (b["gp"] * (1j * b["a"] + b["v"]))); dM[m] = f * (Ex @ (b["gm"] * (1j * b["a"] + b["v"])))
        return (P, M, dP, dM) if deriv else (P, M)
    def grid(self, sig, tt):
        """E+, E- on sig (rows) x tt (cols), separable per band."""
        sig = np.asarray(sig, float); tt = np.asarray(tt, float)
        GP = np.zeros((len(sig), len(tt)), complex); GM = np.zeros_like(GP)
        for k, (lo, hi) in enumerate(self.bands):
            idx = np.nonzero((tt >= lo) & (tt < hi))[0] if k < len(self.bands) - 1 else np.nonzero(tt >= lo)[0]
            if len(idx) == 0: continue
            b = self.B[k]
            A = np.exp(np.outer(sig, b["v"])); Bm = np.exp(1j * np.outer(b["v"], tt[idx]))
            S = sig[:, None] + 1j * tt[None, idx]; f = np.exp(1j * b["a"] * S)
            GP[:, idx] = f * ((A * b["gp"][None, :]) @ Bm); GM[:, idx] = f * ((A * b["gm"][None, :]) @ Bm)
        return GP, GM

def mp_refs(d, s, dps=None):
    """mpmath references at s: (E(s), E(2-s)) from the Lean three-piece form, and (E+, E-) from the incomplete-Gamma closed form
    E+-(s) = sum (S+- - 3a)(n)[(lam n)^-s G(s,lam n) +- (lam n)^(s-2) G(2-s,lam n)] -+ 3 sqrt(Nr) sum a(m)[(mu m)^(1-s) G(s-1,mu m) +- (mu m)^(s-1) G(1-s,mu m)]."""
    s = mp.mpc(s); X = 2 * math.pi * math.sqrt(d["p"]) / 108
    if dps is None: dps = int(35 + abs(float(s.imag)) * math.pi / 2 / math.log(10) + 4 * X / math.log(10))
    with mp.workdps(dps):
        lam = 2 * mp.pi / mp.sqrt(d["p"]); Nr = mp.mpf(d["p"]) / 108; mu = lam * Nr; rN = mp.sqrt(Nr)
        tol = mp.mpf(10) ** (-dps) * mp.exp(-mp.pi * abs(s.imag) / 2)
        S, D, a = d["S"], d["D"], d["aeta"]
        Es = mp.mpc(0); E2 = mp.mpc(0); Ep = mp.mpc(0); Em = mp.mpc(0); s2 = 2 - s
        for n in range(d["n0"], d["NMAX"]):
            x = lam * n; cd = int(round(S[n] - 6 * a[n])); Dn = int(round(D[n]))
            if cd == 0 and Dn == 0:
                continue
            A1 = x ** (-s) * mp.gammainc(s, x); A2 = x ** (s - 2) * mp.gammainc(s2, x)
            Es += cd * A1 + Dn * A2; E2 += cd * A2 + Dn * A1
            cp = mp.mpf(int(round(S[n] + D[n] - 6 * a[n]))) / 2; cm = mp.mpf(int(round(S[n] - D[n] - 6 * a[n]))) / 2
            Ep += cp * (A1 + A2); Em += cm * (A1 - A2)
            if x > 3 * abs(s) + 10 and mp.exp(-x) * 1e6 * n < tol: break
        else:
            raise RuntimeError("NMAX too small")
        for m in range(1, len(a)):
            if a[m] == 0: continue
            x = mu * m; am = int(round(a[m]))
            B1 = x ** (s - 1) * mp.gammainc(1 - s, x); B2 = x ** (1 - s) * mp.gammainc(s - 1, x)
            Es -= 6 * rN * am * B1; E2 -= 6 * rN * am * B2
            Ep -= 3 * rN * am * (B2 + B1); Em += 3 * rN * am * (B2 - B1)
            if x > 3 * abs(s) + 10 and mp.exp(-x) * 1e6 * m < tol: break
        return complex(Es), complex(E2), complex(Ep), complex(Em), complex((Es + E2) / 2), complex((Es - E2) / 2)

def g_mp(d, u, dps=60):
    """edge theta g(u), real u > 0, mpmath (as fl_odd.g_mp)."""
    with mp.workdps(dps):
        u = mp.mpf(u); lam = 2 * mp.pi / mp.sqrt(d["p"]); Nr = mp.mpf(d["p"]) / 108
        if u >= 1:
            cd = d["S"] - 6 * d["aeta"]; tot = mp.mpf(0)
            for n in range(d["n0"], d["NMAX"]):
                if cd[n]: tot += int(round(cd[n])) * mp.exp(-lam * n * u)
                if lam * n * u > dps * 2.4 + 60: break
            return tot
        y = 1 / u; tD = mp.mpf(0)
        for n in range(d["n0"], d["NMAX"]):
            if d["D"][n]: tD += int(round(d["D"][n])) * mp.exp(-lam * n * y)
            if lam * n * y > dps * 2.4 + 60: break
        tA = mp.mpf(0)
        for m in range(1, len(d["aeta"])):
            if d["aeta"][m]: tA += int(round(d["aeta"][m])) * mp.exp(-lam * m * Nr * y)
            if lam * m * Nr * y > dps * 2.4 + 60: break
        return u ** -2 * tD - 6 * mp.sqrt(Nr) / u * tA

def lam_eta_mp(a, s, dps=None):
    """Lambda_eta(s) = (sqrt108/2pi)^s Gamma(s) L(eta,s), weight 1, conductor 108, root number +1, by the incomplete-Gamma split
    at the fixed point: sum a(n)[x^-s G(s,x) + x^(s-1) G(1-s,x)], x = 2 pi n/sqrt 108."""
    s = mp.mpc(s)
    if dps is None: dps = int(30 + abs(float(s.imag)) * math.pi / 2 / math.log(10))
    with mp.workdps(dps):
        c = 2 * mp.pi / mp.sqrt(108); tot = mp.mpc(0); tol = mp.mpf(10) ** (-dps) * mp.exp(-mp.pi * abs(s.imag) / 2)
        for n in range(1, len(a)):
            x = c * n
            if a[n]:
                tot += int(round(a[n])) * (x ** (-s) * mp.gammainc(s, x) + x ** (s - 1) * mp.gammainc(1 - s, x))
            if x > 3 * abs(s) + 10 and mp.exp(-x) * 1e6 * n < tol: break
        return tot

def Phi_mp(d, s):
    """Phi(s) = 6 Gamma(s)(sqrt p/2pi)^s L(eta,s) = 6 (p/108)^(s/2) Lambda_eta(s)."""
    s = mp.mpc(s)
    with mp.workdps(40):
        return complex(6 * (mp.mpf(d["p"]) / 108) ** (s / 2) * lam_eta_mp(d["aeta"], s))
