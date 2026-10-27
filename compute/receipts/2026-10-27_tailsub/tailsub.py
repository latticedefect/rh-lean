# tailsub.py -- TailSubordinate at the cached photon levels (exp/tailsub, 2026-10-27). Run: nice -n 10 sage -python tailsub.py
# Reads rows (5003/20021/50021 from new-physics brandt_rows, read only; 10007/100019 rebuilt in this folder by build_level.sage).
# Writes tailsub.log-style stdout, results.json, lcache.npz (gitignored). See proposal.md for the definitions.
#   R_py(s) = [ M(s) - 6 X^{2-s} Gamma(2-s) L_*(2-s) ] / (6 X^s Gamma(s)),  X = sqrt(p)/2pi,  S = trivial row G0 (S0 = 9)
#   M(s) = sum_i w_i (theta_S(t_i) - S0) (e^{s u_i} + e^{(2-s) u_i}) + S0/(s-2) - S0/s,  t = e^u   (the Lean's M, t in [1, oo))
#   L_* = zeta * L(chi_-3) * E,  E = (1 + 2 4^-s)(1 - 3^-s + 3 9^-s).
#   reading A: G = E / R_py (= 1/R_k, R_k := R_py/E), target 1/(zeta L(chi_-3));  reading B: G = 1/R_py, target 1/L_*.
import sys, os, json, math, time
sys.dont_write_bytecode = True
os.nice(10)
import numpy as np, mpmath as mp
from scipy.special import loggamma
from scipy.optimize import minimize
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "sage", "front_law"))
NPR = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz"
LEVELS = [5003, 10007, 20021, 50021, 100019]
OMEGAS = [0.05, 0.1, 0.25, 0.5]
DY = 0.01
SIG = np.round(np.concatenate([np.arange(0.55, 1.5 + 1e-9, 0.01), np.arange(1.55, 3.0 + 1e-9, 0.05)]), 4)

def Ecoef(s):
    return (1 + 2 * 4.0 ** (-s)) * (1 - 3.0 ** (-s) + 3 * 9.0 ** (-s))

def load_S(p):
    f = NPR % p if p in (5003, 20021, 50021) else os.path.join(HERE, "rows_%d.npz" % p)
    Z = np.load(f)
    S = np.round(Z["G"][0][0].real).astype(np.int64)
    return S, int(Z["window"]), f

def window_check(S, N):
    L = len(S); b = np.zeros(L, dtype=np.int64)
    for d in range(1, L):
        c = [0, 1, -1][d % 3]
        if c: b[d::d] += c
    ep = {1: 1, 4: 2, 3: -1, 9: 3, 12: -2, 36: 6}
    bs = np.zeros(L, dtype=np.int64)
    for k, v in ep.items():
        m = (L - 1) // k
        bs[k:k * m + 1:k] += v * b[1:m + 1]
    first = next((n for n in range(1, L) if S[n] != 6 * bs[n]), None)
    return int(S[0]), first, N

# ---------------------------------------------------------------- level object
class Level:
    def __init__(self, p):
        self.p = p; S, self.N, self.file = load_S(p); self.S = S
        self.X = math.sqrt(p) / (2 * math.pi); self.lnX = math.log(self.X); self.S0 = float(S[0])
        nmax = int(min(len(S) - 1, 60 * self.X)); n = np.arange(1, nmax + 1)
        x, w = np.polynomial.legendre.leggauss(16)
        umax = math.log(70 * self.X); m = int(math.ceil(umax / 0.1)); e = np.linspace(0, umax, m + 1)
        a = e[:-1, None]; b = e[1:, None]
        self.u = (0.5 * (b - a) * x + 0.5 * (a + b)).ravel(); wu = (0.5 * (b - a) * w).ravel()
        t = np.exp(self.u)
        th = np.exp(-np.outer(t, n) / self.X) @ S[1:nmax + 1].astype(float)
        self.A = wu * th
        self.Y = math.sqrt(5 * math.log(self.N))
    def fricke(self, y=1.3):
        n = np.arange(0, len(self.S)); S = self.S.astype(float)
        th = lambda t: float(np.sum(S * np.exp(-n * t / self.X)))
        return th(1 / y), y * y * th(y)
    def M(self, s):
        s = np.atleast_1d(np.asarray(s, complex)); out = np.empty(s.shape, complex)
        for i in range(0, s.size, 1500):
            sl = s.ravel()[i:i + 1500]
            out.ravel()[i:i + 1500] = np.exp(np.outer(sl, self.u)) @ self.A + np.exp(np.outer(2 - sl, self.u)) @ self.A
        return out + self.S0 / (s - 2) - self.S0 / s
    def R(self, s, Lw):
        """R_py(s) given Lw = L_*(2-s)."""
        s = np.asarray(s, complex)
        F = self.M(s) * np.exp(-s * self.lnX - loggamma(s)) / 6
        D = np.exp((2 - 2 * s) * self.lnX + loggamma(2 - s) - loggamma(s)) * Lw
        return F - D

def nudge(s):
    s = np.array(s, complex)
    for z in (1.0, 2.0, 3.0): s[np.abs(s - z) < 1e-9] += 1e-6j
    return s

# ---------------------------------------------------------------- zeta*L(chi_-3) table
def zl(pt):
    mp.mp.dps = 15
    s = mp.mpc(pt[0], pt[1])
    v = mp.zeta(s) * mp.dirichlet(s, [0, 1, -1])
    return (float(v.real), float(v.imag))
def ZL_point(s):
    return complex(*zl((s.real, s.imag)))

def ys_for(Yk): return np.unique(np.round(np.concatenate([np.arange(0, Yk, DY), [Yk]]), 10))

def build_table(ys_all):
    f = os.path.join(HERE, "lcache.npz")
    if os.path.exists(f):
        Z = np.load(f)
        if Z["ys"].shape == ys_all.shape and np.allclose(Z["ys"], ys_all): return Z["ZA"], Z["ZB"]
    PA = [(float(s), float(y)) for s in SIG for y in ys_all]
    PB = [(float(2 - s), float(y)) for s in SIG for y in ys_all]
    PA = [(a, b if (abs(a - 1) > 1e-9 or b > 1e-9) else 1e-6) for a, b in PA]
    PB = [(a, b if (abs(a - 1) > 1e-9 or b > 1e-9) else 1e-6) for a, b in PB]
    with Pool(8) as P:
        ZA = np.array([complex(*r) for r in P.map(zl, PA, chunksize=500)]).reshape(len(SIG), len(ys_all))
        ZB = np.array([complex(*r) for r in P.map(zl, PB, chunksize=500)]).reshape(len(SIG), len(ys_all))
    np.savez(f, ys=ys_all, ZA=ZA, ZB=ZB)
    return ZA, ZB

# ---------------------------------------------------------------- point functions (continuous), for refinement
def G_point(L, s, reading):
    s = complex(nudge([s])[0]); w = 2 - s
    Ls = ZL_point(w.conjugate()).conjugate() * Ecoef(w)          # L_*(2-s) = conj(ZL(conj w)) E(w)
    R = complex(L.R(np.array([s]), np.array([Ls]))[0])
    return (Ecoef(s) / R) if reading == "A" else (1 / R)
def T_point(s, reading):
    s = complex(nudge([s])[0]); z = ZL_point(s)
    return (1 / z) if reading == "A" else (1 / (z * Ecoef(s)))

def refine(fun, s0, left, Yk):
    def obj(v):
        sg, y = v
        if sg < left or sg > 3 or y < 0 or y > Yk: return 1e9
        return -abs(fun(complex(sg, y))) * math.exp(-y * y / 2)
    r = minimize(obj, [s0.real, s0.imag], method="Nelder-Mead", options=dict(xatol=1e-7, fatol=1e-12, maxiter=400))
    return -r.fun, complex(r.x[0], r.x[1])

def winding(R, sig_idx_left, ytop):
    """R[sigma, y>=0] on the grid (conj symmetry); winding of R along the closed boundary of [sig_left, 3] x [-Y, Y]."""
    il = sig_idx_left; ie = R.shape[0] - 1; jt = ytop
    bottom = np.conj(R[il:, jt])
    right = np.concatenate([np.conj(R[ie, jt:0:-1]), R[ie, 0:jt + 1]])
    top = R[np.arange(ie - 1, il - 1, -1), jt]
    left = np.concatenate([R[il, jt::-1], np.conj(R[il, 1:jt + 1])])
    path = np.concatenate([bottom, right[1:], top, left[1:], bottom[:1]])
    d = np.angle(path[1:] / path[:-1])
    return float(d.sum() / (2 * math.pi)), float(np.abs(d).max()), len(path)

# ---------------------------------------------------------------- main
def main():
    t0 = time.time(); out = {}
    Ys = {p: math.sqrt(5 * math.log(p // 108)) for p in LEVELS}
    ys_all = np.unique(np.round(np.concatenate([np.arange(0, 5.85, DY)] + [[Ys[p]] for p in LEVELS]), 10))
    print("building zeta*L(chi_-3) table: %d sigma x %d y x 2" % (len(SIG), len(ys_all)), flush=True)
    ZA, ZB = build_table(ys_all); print("table done %.0fs" % (time.time() - t0), flush=True)
    for p in LEVELS:
        L = Level(p); Yk = L.Y; ys = ys_for(Yk)
        S0, first, N = window_check(L.S, L.N)
        fr = L.fricke()
        print("\n=== p = %d  N = %d  Y = %.4f  S0 = %d  X = %.3f  rows: %s" % (p, N, Yk, S0, L.X, L.file), flush=True)
        print("window: S(n) = 6 b_*(n) for 1 <= n < %s (N = %d); Fricke theta(1/y) vs y^2 theta(y), y=1.3: %.10g %.10g (rel %.1e)" % (first, N, fr[0], fr[1], abs(fr[0] / fr[1] - 1)), flush=True)
        idx = np.searchsorted(ys_all, ys); assert np.allclose(ys_all[idx], ys)
        s2 = SIG[:, None] + 1j * ys[None, :]
        PA = ZA[:, idx]; PB = ZB[:, idx]
        sn = nudge(s2.ravel()).reshape(s2.shape)
        # L_*(2-s) = conj( ZL(2-sigma + i y) * E(2-sigma + i y) )   [ZB is ZL at (2-sigma) + i y]
        EB = Ecoef(((2 - SIG)[:, None] + 1j * ys[None, :]))
        Lw = np.conj(PB * EB)
        # grid points that were nudged (s = 1, 2, 3 on the real axis): Gamma(2-s) has a pole at 2, 3 and L_*(2-s) must be taken at the nudged point
        for (a, j) in zip(*np.nonzero(np.abs(sn - s2) > 0)):
            w = 2 - sn[a, j]; Lw[a, j] = ZL_point(w.conjugate()).conjugate() * Ecoef(w)
        Rg = L.R(sn, Lw)
        Es = Ecoef(sn)
        GA = Es / Rg; GB = 1 / Rg
        one = (np.abs(s2 - 1) < 1e-9); GA[one] = 0; GB[one] = 0
        TA = 1 / PA; TB = 1 / (PA * Es); TA[one] = 0; TB[one] = 0
        wgt = np.exp(-ys ** 2 / 2)[None, :]
        # mpmath cross-check at 2 points (30 digits, fl_xi_common incomplete-Gamma form)
        import fl_xi_common as XI
        chk = []
        for sp in (0.6 + 2.3j, 1.5 + 0.7j):
            with mp.workdps(30):
                s = mp.mpc(sp); X = mp.sqrt(p) / (2 * mp.pi)
                Rm = (XI.Lam_lev(L.S, p, s) - 6 * X ** (2 - s) * mp.gamma(2 - s) * XI.Lstar(2 - s)) / (6 * X ** s * mp.gamma(s))
                Rm = complex(Rm)
            Rn = complex(L.R(np.array([sp]), np.array([ZL_point(complex(2 - sp).conjugate()).conjugate() * Ecoef(2 - sp)]))[0])
            chk.append(dict(s=[sp.real, sp.imag], mp=[Rm.real, Rm.imag], np=[Rn.real, Rn.imag], rel=abs(Rn / Rm - 1)))
            print("mp check s=%s: mpmath R=%s numpy R=%s rel diff %.2e" % (sp, Rm, Rn, abs(Rn / Rm - 1)), flush=True)
        # R_py vs L_* (level error) at a few points
        Lstar_g = PA * Es
        err = np.abs(Rg - Lstar_g)
        far = (np.abs(s2 - 1) > 0.3)
        errf = np.where(far, err, 0.0); relf = np.where(far, err / np.abs(Lstar_g), 0.0)
        print("max |R_py - L_*| over box away from s=1 (|s-1|>0.3): %.3e at s=%s ; relative %.3e ; max |R_py - L_*| for y>=Y/2: %.3e" % (errf.max(), s2.ravel()[errf.argmax()], relf.max(), err[:, ys >= Yk / 2].max()), flush=True)
        res = dict(p=p, N=int(N), Y=Yk, S0=S0, window_first_mismatch=first, fricke_rel=abs(fr[0] / fr[1] - 1), mpcheck=chk,
                   max_err_R_minus_Lstar_away_from_1=float(errf.max()), max_rel_err_away_from_1=float(relf.max()), max_err_y_ge_half_Y=float(err[:, ys >= Yk / 2].max()), boxes={})
        for om in OMEGAS:
            left = 0.5 + om; il = int(np.argmin(np.abs(SIG - left)))
            sub = slice(il, None)
            mask_sig = SIG >= left - 1e-9
            box = dict(left=left)
            # zero count
            wd, dmax, npath = winding(Rg, il, len(ys) - 1)
            box["pole_on_boundary"] = bool(abs(left - 1.0) < 1e-9)
            box["winding"] = wd; box["zeros_minus_poles"] = wd; box["zeros"] = (None if abs(left - 1.0) < 1e-9 else int(round(wd)) + 1); box["max_phase_step"] = dmax; box["path_pts"] = npath
            aR = np.abs(Rg[sub, :]); jm = np.unravel_index(aR.argmin(), aR.shape)
            box["min_absR"] = float(aR.min()); box["min_absR_at"] = [float(SIG[sub][jm[0]]), float(ys[jm[1]])]
            for rd, G, T in (("A", GA, TA), ("B", GB, TB)):
                V = np.abs(G[sub, :]) * wgt; VT = np.abs(T[sub, :]) * wgt
                i = np.unravel_index(V.argmax(), V.shape); iT = np.unravel_index(VT.argmax(), VT.shape)
                bd = np.zeros_like(V, bool); bd[0, :] = True; bd[-1, :] = True; bd[:, -1] = True
                s_gm = complex(SIG[sub][i[0]], ys[i[1]]); s_tm = complex(SIG[sub][iT[0]], ys[iT[1]])
                Mref, sref = refine(lambda z: G_point(L, z, rd), s_gm, left, Yk)
                Tref, tref = refine(lambda z: T_point(z, rd), s_tm, left, Yk)
                dev = np.abs(G[sub, :] - T[sub, :]) * wgt; idv = np.unravel_index(dev.argmax(), dev.shape)
                hi = ys >= 2.0
                box[rd] = dict(M_grid=float(V.max()), M_at=[s_gm.real, s_gm.imag], M_refined=Mref, M_refined_at=[sref.real, sref.imag],
                               target_grid=float(VT.max()), target_at=[s_tm.real, s_tm.imag], target_refined=Tref, target_refined_at=[tref.real, tref.imag],
                               M_over_target=Mref / Tref, max_on_boundary=float(V[bd].max()), max_y_ge_2=float(V[:, hi].max()),
                               top_edge_max=float(V[:, -1].max()), max_weighted_dev_from_target=float(dev.max()), dev_at=[float(SIG[sub][idv[0]]), float(ys[idv[1]])],
                               max_abs_G=float(np.abs(G[sub, :]).max()))
            res["boxes"]["%.2f" % om] = box
            print("omega %.2f: zeros %s (winding %.4f, max step %.2f); min|R_py| %.3e at %s | A: M=%.6g (at %s) target %.6g ratio %.6f | B: M=%.6g target %.6g ratio %.6f" % (
                om, box["zeros"], wd, dmax, box["min_absR"], box["min_absR_at"], box["A"]["M_refined"], np.round(box["A"]["M_refined_at"], 4),
                box["A"]["target_refined"], box["A"]["M_over_target"], box["B"]["M_refined"], box["B"]["target_refined"], box["B"]["M_over_target"]), flush=True)
        out[str(p)] = res
        json.dump(out, open(os.path.join(HERE, "results.json"), "w"), indent=1)
        print("level done %.0fs" % (time.time() - t0), flush=True)

if __name__ == "__main__":
    main()
