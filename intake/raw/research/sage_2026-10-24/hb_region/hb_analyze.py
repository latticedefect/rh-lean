# hb_region, step 3: the domination region of the Fricke pair, per level. Reads hbgrid_<p>.npz, leta_grid.npz,
# ../forward_zeros/zeros_<p>.json. Usage: OPENBLAS_NUM_THREADS=1 sage -python hb_analyze.py NCPU  -> hb.json, hb.log, tables.md
#
# r(s) = |Lambda_D(s)| / |Lambda_S(s)|, Lambda_D from the swapped-row quadrature (A = 1.3), Lambda_S from A = 1.
# Front: |F_p - L(eta)| < eps, F_p = Lambda_S / (Gamma(s) (sqrt p/2pi)^s) / 6, on sigma in [0.50, 1.20];
# t_f(sigma; eps) = first grid t where it fails (as ../forward_zeros/fz_front.sage). "front height" = t_f(1/2; 1e-6).
# sigma_HB(p; T) on the grid = smallest grid sigma0 in [0.50, 3.00] such that r < 1 - 1e-9 at every grid point with
# sigma >= sigma0, t <= T (r within 1e-9 of 1 counts as "= 1", not dominated).
# Line Re s = 1: log r(1 + d + it) = -2 d Re(Lambda_S'/Lambda_S)(1 + it) + O(d^3) (r(2 - conj s) = 1/r(s), real
# coefficients), so domination just right of the line <=> Re(Lambda_S'/Lambda_S)(1 + it) > 0; measured on t = 0.001 k
# and checked directly at d = 1e-3 (Lambda_S by QR at sigma = 1 -+ d on the same fine t grid).
# Shifted pairs (supplementary; not the pair the Lean consumes): R_c(s) = |Lambda_S(2c - conj s)| / |Lambda_S(s)| on
# c < Re s <= min(3, 2c + 1), c = 0.50 .. 1.20 step 0.01; R_1 = r.
import sys, os, json, math, time
HERE = os.getcwd(); FZ = os.path.join(HERE, "..", "forward_zeros")
sys.path.insert(0, FZ)
import numpy as np
from sage.all import pari, CC, parallel
from fz_common import *
sys.stdout.reconfigure(line_buffering=True)
NCPU = int(sys.argv[1]) if len(sys.argv) > 1 else 12
T0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - T0), *a)
LG = np.load("leta_grid.npz"); LSIG = LG["SIG"]; LV = LG["L"]; GAM = LG["gamma"]
EPS1 = 1e-9
SIG_TAB = [0.50, 0.55, 0.60, 0.65, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 0.99, 1.00, 1.01, 1.02, 1.05, 1.10, 1.15, 1.20]
pari.set_real_precision(30)
Leta = pari('lfundiv(lfuncreate(x^3-2),lfuncreate(1))'); Leta_i = pari.lfuninit(Leta, [1, 2.1, 41])
def Leta_at(s): return complex(pari.lfun(Leta_i, CC(float(s.real), float(s.imag))))
BANDS = [(0.0, 5.0), (5.0, 10.0), (10.0, 15.0), (15.0, 20.0), (20.0, 25.0), (25.0, 30.0), (30.0, 35.0), (35.0, 40.0)]

@parallel(ncpus=NCPU)
def offline(p, row, d_, k):
    """|Lambda_S| at sigma = 1 - d and 1 + d on t = 0.001 j in band k (direct check of the line criterion)."""
    d = load(p, row); a, b = BANDS[k]
    q = QR(d, band_alpha(b))
    TL = 0.001 * np.arange(1, 40001)
    il = np.nonzero((TL > a + 1e-12) & (TL <= b + 1e-12))[0]
    lo = np.zeros(len(il)); hi = np.zeros(len(il))
    for c in range(0, len(il), 1000):
        tt = TL[il[c:c + 1000]]
        lo[c:c + 1000] = np.abs(q.lam(1.0 - d_ + 1j * tt)); hi[c:c + 1000] = np.abs(q.lam(1.0 + d_ + 1j * tt))
    return il.tolist(), lo, hi

def idx(arr, x):
    i = int(np.argmin(np.abs(arr - x))); assert abs(arr[i] - x) < 1e-9, (x, arr[i]); return i

res = {}; md = []
for p in LEVELS:
    G = np.load("hbgrid_%d.npz" % p); TT = G["TT"]; SIGS = G["SIGS"]; SIGD = G["SIGD"]; TL = G["TL"]
    Zall = json.load(open(os.path.join(FZ, "zeros_%d.json" % p)))
    for row in ("eta", "triv"):
        LS = G["LS_" + row]; LD = G["LD_" + row]
        iS0 = idx(SIGS, 0.5)
        LSd = LS[iS0:iS0 + len(SIGD)]                       # Lambda_S on SIGD
        r = np.abs(LD) / np.abs(LSd)
        logr = np.log(r)
        zs = [complex(z["re"], z["im"]) for z in Zall[row]["zeros"] if 0 < z["im"] <= 40.5]
        R = dict(p=p, row=row)
        # --- front (eta only) on sigma in [0.50, 1.20]
        ia = idx(SIGD, 0.5); ib = idx(SIGD, 1.2)
        tf6 = np.full(ib + 1, np.inf); tf3 = np.full(ib + 1, np.inf)
        if row == "eta":
            S2 = SIGD[:ib + 1, None] + 1j * TT[None, :]
            F = LSd[:ib + 1] / gamma_fac(p, S2) / 6.0
            E = np.abs(F - LV)
            for i in range(ib + 1):
                b6 = np.nonzero(E[i] >= 1e-6)[0]; b3 = np.nonzero(E[i] >= 1e-3)[0]
                tf6[i] = TT[b6[0]] if len(b6) else np.inf; tf3[i] = TT[b3[0]] if len(b3) else np.inf
            # front "height" = largest t with all t' <= t in front, at sigma = 1/2 (0 if empty)
            R["E_at_055_005"] = float(E[idx(SIGD, 0.55), 0])
        def below(tf):  # last in-front grid t (t_f is the first failing t)
            return 0.0 if tf <= TT[0] else float(tf - 0.05)
        Th6 = below(tf6[0]) if row == "eta" else 0.0
        Th3 = below(tf3[0]) if row == "eta" else 0.0
        R["front_height_1e-6"] = Th6; R["front_height_1e-3"] = Th3
        R["tf6"] = {"%.2f" % SIGD[i]: float(tf6[i]) for i in range(ib + 1)}
        R["tf3"] = {"%.2f" % SIGD[i]: float(tf3[i]) for i in range(ib + 1)}
        # --- per-sigma maxima
        per = {}
        for x in [round(0.5 + 0.01 * a, 2) for a in range(71)]:
            i = idx(SIGD, x)
            ent = dict(max_all=float(r[i].max()), t_max_all=float(TT[np.argmax(r[i])]), min_all=float(r[i].min()), t_min_all=float(TT[np.argmin(r[i])]))
            for T in (10.0, 20.0):
                m = TT <= T + 1e-9; ent["max_T%d" % T] = float(r[i][m].max()); ent["min_T%d" % T] = float(r[i][m].min())
            if row == "eta":
                inf_ = TT < tf6[i] - 1e-9
                ent["in_front_n"] = int(inf_.sum())
                ent["max_in"] = float(r[i][inf_].max()) if inf_.any() else None
                ent["min_in"] = float(r[i][inf_].min()) if inf_.any() else None
                ent["max_above"] = float(r[i][~inf_].max()); ent["min_above"] = float(r[i][~inf_].min())
                inf3 = TT < tf3[i] - 1e-9
                ent["max_in3"] = float(r[i][inf3].max()) if inf3.any() else None
                ent["min_in3"] = float(r[i][inf3].min()) if inf3.any() else None
            per["%.2f" % x] = ent
        R["per_sigma"] = per
        # --- sigma_HB on the grid
        dom = r < 1 - EPS1
        def sigHB(T):
            m = TT <= T + 1e-9
            if not m.any(): return None
            ok = dom[:, m].all(axis=1)               # sigma rows fully dominated up to T
            j = len(SIGD) - 1
            if not ok[j]: return float("nan")
            while j > 0 and ok[j - 1]: j -= 1
            return float(SIGD[j])
        Ts = {"front1e-6": Th6, "front1e-3": Th3, "10": 10.0, "20": 20.0, "40": 40.0}
        R["sigma_HB_grid"] = {k: (sigHB(T) if T > 0 else None) for k, T in Ts.items()}
        # line Re s = 1
        i1 = idx(SIGD, 1.0)
        R["max_abs_r_minus_1_on_line"] = float(np.max(np.abs(r[i1] - 1)))
        L0 = G["line0_" + row]; L1 = G["line1_" + row]
        q = (L1 / L0).real
        R["line_min_ReLprime_over_L"] = {k: float(q[TL <= T + 1e-12].min()) for k, T in Ts.items() if T > 0}
        R["line_max_abs_ReLprime_over_L"] = float(np.max(np.abs(q)))
        R["line_t_at_min"] = float(TL[np.argmin(q)])
        # first-order check against the grid at d = 0.01
        i101 = idx(SIGD, 1.01)
        jl = np.array([int(round(t / 0.001)) - 1 for t in TT])
        pred = -0.02 * q[jl]
        R["first_order_check_d001_max_abs"] = float(np.max(np.abs(logr[i101] - pred)))
        # direct at d = 1e-3
        lo = np.zeros(len(TL)); hi = np.zeros(len(TL))
        for (args, kw), (il, a_, b_) in offline([(p, row, 1e-3, k) for k in range(8)]):
            lo[il] = a_; hi[il] = b_
        rd = lo / hi    # r(1 + d + it) = |Lambda_S(1 - d + it)| / |Lambda_S(1 + d + it)|
        R["direct_d1e-3"] = {k: float(rd[TL <= T + 1e-12].max()) for k, T in Ts.items() if T > 0}
        R["direct_d1e-3_vs_first_order"] = float(np.max(np.abs(np.log(rd) + 2e-3 * q)))
        # --- r = 1 contour: grid points with |log r| < 1e-8, and sign changes of log r not touching those
        on = np.abs(logr) < 1e-8
        R["contour_points_sigmas"] = sorted(set("%.2f" % SIGD[i] for i in np.nonzero(on.any(axis=1))[0]))
        R["contour_points_count"] = int(on.sum())
        sg = np.sign(logr); sg[on] = 0
        chS = (sg[1:, :] * sg[:-1, :] < 0)        # sign change between sigma neighbours, neither on contour
        chT = (sg[:, 1:] * sg[:, :-1] < 0)
        R["sign_changes_sigma_dir"] = int(chS.sum()); R["sign_changes_t_dir"] = int(chT.sum())
        R["sign_left_of_1"] = sorted(set(int(v) for v in np.unique(sg[:i1]))); R["sign_right_of_1"] = sorted(set(int(v) for v in np.unique(sg[i1 + 1:])))
        R["max_r_right_of_1"] = float(r[i1 + 1:].max()); R["argmax_right"] = [float(SIGD[i1 + 1 + np.unravel_index(np.argmax(r[i1 + 1:]), r[i1 + 1:].shape)[0]]), float(TT[np.unravel_index(np.argmax(r[i1 + 1:]), r[i1 + 1:].shape)[1]])]
        R["min_r_left_of_1"] = float(r[:i1].min())
        R["r_at_sigma_right"] = {"%.2f" % x: float(r[idx(SIGD, x)].max()) for x in (1.01, 1.05, 1.1, 1.2, 1.5, 2.0, 2.5, 3.0)}
        # --- zeros
        zin = sorted([z for z in zs if z.real >= 0.5], key=lambda z: z.imag)
        R["zeros_S_re_ge_half"] = [[z.real, z.imag] for z in zin]
        R["max_re_zero_T"] = {k: (max([z.real for z in zs if z.imag <= T], default=None)) for k, T in Ts.items() if T > 0}
        # r near Lambda_D zeros 2 - conj(rho) (Re in [1.28, 1.61] for eta): grid minimum within 0.03
        rz = []
        for z in zs:
            w = complex(2 - z.real, z.imag)
            if 0.5 <= w.real <= 3.0:
                m = (np.abs(SIGD[:, None] + 1j * TT[None, :] - w) < 0.03)
                if m.any(): rz.append([w.real, w.imag, float(r[m].min())])
        R["r_min_near_LD_zeros"] = rz
        rs = []
        for z in zin:
            m = (np.abs(SIGD[:, None] + 1j * TT[None, :] - z) < 0.03)
            if m.any(): rs.append([z.real, z.imag, float(r[m].max())])
        R["r_max_near_LS_zeros"] = rs
        # --- shifted pairs R_c
        sh = {}
        for c in [round(0.5 + 0.01 * a, 2) for a in range(71)]:
            ic = idx(SIGS, c)
            cols = []
            for i in range(ic + 1, len(SIGS)):
                x = SIGS[i]
                if x > 2 * c + 1 + 1e-9: break
                im = idx(SIGS, 2 * c - x)
                cols.append(np.abs(LS[im]) / np.abs(LS[i]))
            Rc = np.array(cols)
            ent = {}
            for k, T in Ts.items():
                if T <= 0: continue
                m = TT <= T + 1e-9
                ent[k] = float(Rc[:, m].max())
            ent["sigma_range"] = [float(SIGS[ic + 1]), float(SIGS[ic + len(cols)])]
            sh["%.2f" % c] = ent
        R["shifted_max"] = sh
        def cstar(k):
            cs = [c for c in sh if sh[c].get(k) is not None]
            okc = [c for c in cs if sh[c][k] < 1 - EPS1]
            # smallest c such that every c' >= c (in the list) is dominated
            cs_sorted = sorted(cs, key=float)
            j = len(cs_sorted) - 1
            if cs_sorted[j] not in okc: return None
            while j > 0 and cs_sorted[j - 1] in okc: j -= 1
            return float(cs_sorted[j])
        R["sigma_star_shifted"] = {k: cstar(k) for k, T in Ts.items() if T > 0}
        res["%d_%s" % (p, row)] = R
        log("p=%d row=%s: front heights (sigma=1/2) 1e-6: %.2f, 1e-3: %.2f; |F-L| at 0.55+0.05i %s" % (p, row, Th6, Th3, R.get("E_at_055_005")))
        log("   sigma_HB grid: %s" % R["sigma_HB_grid"])
        log("   max|r-1| on Re s=1: %.2e; min Re(L'/L)(1+it) by T: %s (at t=%.3f); max |Re L'/L| on line %.3g" % (
            R["max_abs_r_minus_1_on_line"], R["line_min_ReLprime_over_L"], R["line_t_at_min"], R["line_max_abs_ReLprime_over_L"]))
        log("   first-order check at d=0.01: max |log r - (-0.02 Re L'/L)| = %.2e; direct d=1e-3: max r by T %s; vs first order %.2e" % (
            R["first_order_check_d001_max_abs"], R["direct_d1e-3"], R["direct_d1e-3_vs_first_order"]))
        log("   contour |log r|<1e-8 at sigmas %s (%d points); sign changes off the contour: sigma-dir %d, t-dir %d; signs left %s right %s" % (
            R["contour_points_sigmas"], R["contour_points_count"], R["sign_changes_sigma_dir"], R["sign_changes_t_dir"], R["sign_left_of_1"], R["sign_right_of_1"]))
        log("   max r right of 1: %.4f at %s; min r left of 1: %.4f; max_t r at sigma: %s" % (
            R["max_r_right_of_1"], R["argmax_right"], R["min_r_left_of_1"], {k: "%.3g" % v for k, v in R["r_at_sigma_right"].items()}))
        log("   zeros of Lambda_S with Re >= 1/2: %d; max Re rho by T: %s; r max near them: %s" % (
            len(zin), R["max_re_zero_T"], ["%.3f+%.2fi:%.2g" % tuple(x) for x in rs[:12]]))
        log("   r min near Lambda_D zeros 2-conj(rho): %s" % (["%.3f+%.2fi:%.2g" % tuple(x) for x in rz[:12]]))
        log("   shifted pairs: sigma*_HB (inf c with R_c < 1 right of c) by T: %s" % R["sigma_star_shifted"])
        log("   shifted max R_c at c = 0.50/0.55/0.60/0.70/0.80/0.90/1.00/1.10 (T=40): %s" % (
            ["%.3g" % sh["%.2f" % c]["40"] for c in (0.5, 0.55, 0.6, 0.7, 0.8, 0.9, 1.0, 1.1)]))
        if row == "eta":
            log("   per sigma (max all / max in front / max above / min all): " + "; ".join(
                "%s: %.3g/%s/%.3g/%.3g" % (k, per[k]["max_all"], ("%.3g" % per[k]["max_in"]) if per[k]["max_in"] is not None else "-",
                                           per[k]["max_above"], per[k]["min_all"]) for k in ("%.2f" % x for x in SIG_TAB)))

# --- trend: r(0.55 + it) inside the front, and the front-model prediction
tr = {}
TT = 0.05 * np.arange(1, 801)
for sig0 in (0.55, 0.60, 0.75):
    i = idx(LSIG, sig0)
    Lm = np.array([Leta_at(complex(2 - sig0, t)) for t in TT])
    for p in LEVELS:
        G = np.load("hbgrid_%d.npz" % p)
        SIGD = G["SIGD"]; SIGS = G["SIGS"]
        r = np.abs(G["LD_eta"][idx(SIGD, sig0)]) / np.abs(G["LS_eta"][idx(SIGS, sig0)])
        gp = lambda s: gamma_fac(p, s)
        pred = np.abs(gp(2 - sig0 + 1j * TT) * Lm) / np.abs(gp(sig0 + 1j * TT) * LV[i])
        R = res["%d_eta" % p]
        tf6 = R["tf6"]["%.2f" % sig0]; tf3 = R["tf3"]["%.2f" % sig0]
        # the prediction needs both s and 2 - conj s in the front; 2 - sig0 > 1.2 is outside the front grid, so use
        # |r/pred - 1| as the measured model error
        ent = {}
        for lab, tf in (("1e-6", tf6), ("1e-3", tf3)):
            m = TT < tf - 1e-9
            if m.any():
                ent[lab] = dict(n=int(m.sum()), t_max=float(TT[m].max()), r_min=float(r[m].min()), r_max=float(r[m].max()),
                                r_median=float(np.median(r[m])), pred_relerr_max=float(np.max(np.abs(r[m] / pred[m] - 1))))
        ent["fixed_t"] = {"%.1f" % t: [float(r[idx(TT, t)]), float(pred[idx(TT, t)])] for t in (0.5, 1.0, 2.0, 3.0, 5.0, 10.0, 20.0, 40.0)}
        ent["min_all_t40"] = float(r.min())
        tr["%.2f_%d" % (sig0, p)] = ent
        log("trend sigma=%.2f p=%d: %s" % (sig0, p, json.dumps(ent)))
# log-log slopes of r(sig0 + it) at fixed t against p
fits = {}
for sig0 in (0.55, 0.60, 0.75):
    for t in ("0.5", "1.0", "2.0", "3.0", "5.0", "10.0", "20.0", "40.0"):
        y = np.log([tr["%.2f_%d" % (sig0, p)]["fixed_t"][t][0] for p in LEVELS]); x = np.log(np.array(LEVELS, float))
        A_ = np.vstack([x, np.ones(3)]).T; sl, ic = np.linalg.lstsq(A_, y, rcond=None)[0]
        sl12 = (y[1] - y[0]) / (x[1] - x[0]); sl23 = (y[2] - y[1]) / (x[2] - x[1])
        fits["%.2f_t%s" % (sig0, t)] = dict(slope=float(sl), slope_5003_20021=float(sl12), slope_20021_50021=float(sl23), model_slope=1 - sig0)
    log("log-log slope of r(%.2f + it) vs p at t = 0.5/1/2/3/5/10/20/40: %s (model (p/108)^(1-sigma): %.2f)" % (
        sig0, ["%.3f" % fits["%.2f_t%s" % (sig0, t)]["slope"] for t in ("0.5", "1.0", "2.0", "3.0", "5.0", "10.0", "20.0", "40.0")], 1 - sig0))
res["trend"] = tr; res["fits"] = fits
json.dump(res, open("hb.json", "w"), indent=1, default=float)
log("done")
