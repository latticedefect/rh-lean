# ss_zeros.py -- parts (A), (B), (D): zeros of the W-sectors Lambda^+, Lambda^- (and of Lambda_S, controls) at level p.
# Usage: PYTHONDONTWRITEBYTECODE=1 sage -python ss_zeros.py p [objects]   -> zeros_<p>.json, zeros_<p>.log
# Objects (S, D) for fz_common.QR (Fricke theta_S(1/y) = +y^2 theta_D(y), KAPPA = +1):
#   row   = (S, D)            the eta row, Lambda_S
#   plus  = (S+, S+)          W = +1 sector, FE Lambda(2-s) = +Lambda(s)
#   minus = (S-, -S-)         W = -1 sector, FE Lambda(2-s) = -Lambda(s)
#   crow/cplus/cminus         the random photon-free control (167, 1013 only), same split
#   triv  = (S0c, S0c)        trivial row, cusp part (W-fixed: one sector)
import sys, os, json, math, time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import mpmath as mp
import fz_common as fz
from scipy.special import loggamma
p = int(sys.argv[1])
OBJ = sys.argv[2].split(",") if len(sys.argv) > 2 else None
T0 = time.time()
LOG = open("zeros_%d.log" % p, "a")
def log(*a):
    s = "[p=%d %7.1fs] " % (p, time.time() - T0) + " ".join(str(x) for x in a)
    print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
NP = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz"
FIXCELL = {5003: 0, 20021: 2, 50021: 2}
if p in (167, 1013):
    Z = np.load("rows_%d.npz" % p)
    S, D, Sp, Sm = Z["S"], Z["D"], Z["Sp"], Z["Sm"]
    N = int(Z["window"]); aeta = Z["aeta"]
    extra = dict(crow=(Z["CS"], Z["CD"]), cplus=((Z["CS"] + Z["CD"]) / 2, (Z["CS"] + Z["CD"]) / 2),
                 cminus=((Z["CS"] - Z["CD"]) / 2, -(Z["CS"] - Z["CD"]) / 2), triv=(Z["S0c"], Z["S0c"]))
else:
    Z = np.load(NP % p)
    S = Z["G"][1][1].real.copy(); D = Z["D_f%d_r1" % FIXCELL[p]].real.copy()
    S[0] = 0; D[0] = 0
    Sp = (S + D) / 2; Sm = (S - D) / 2
    N = int(Z["window"]); aeta = Z["aeta"].real
    extra = {}
objs = dict(row=(S, D), plus=(Sp, Sp), minus=(Sm, -Sm)); objs.update(extra)
if OBJ: objs = {k: v for k, v in objs.items() if k in OBJ}
n0 = int(np.nonzero(D)[0][0])
log("window N = %d, first D != 0 at n0 = %d, NMAX = %d; S+(n) = S-(n) = 3 a_eta(n) for n < n0: %s; S+(1), S-(1) = %g, %g"
    % (N, n0, len(S) - 1, bool(np.all(Sp[1:n0] == 3 * aeta[1:n0]) and np.all(Sm[1:n0] == 3 * aeta[1:n0])), Sp[1], Sm[1]))
def mk(Sx, Dx, name):
    Sx = np.array(Sx, float).copy(); Dx = np.array(Dx, float).copy(); Sx[0] = 0; Dx[0] = 0
    return dict(p=p, row="obj_" + name, S=Sx, D=Dx)
# ---- FE sign by A-independence, mpmath (dps 30 + height term), real A = 1 vs 1.3, right and wrong sign
def fe_check(name, Sx, eps_list):
    res = {}
    for eps in eps_list:
        d = mk(Sx, eps * Sx, name)
        errs = []
        for s in (0.7 + 3.1j, 1.3 + 9.7j, 0.4 + 17.3j):
            dps = int(30 + abs(s.imag) * math.pi / 2 / math.log(10))
            a = fz.lam_mp(d, s, A=1.0, dps=dps); b = fz.lam_mp(d, s, A=1.3, dps=dps)
            errs.append(abs(a / b - 1))
        res[eps] = max(errs)
    return res
SIG = -0.993 + 0.02 * np.arange(200)
TT = 0.011 + 0.02 * np.arange(2016)
BANDS = [(0.0, 5.0), (5.0, 10.0), (10.0, 15.0), (15.0, 20.0), (20.0, 25.0), (25.0, 30.0), (30.0, 35.0), (35.0, 40.32)]
def band_of(t):
    for k, (a, b) in enumerate(BANDS):
        if a <= t < b: return k
    return len(BANDS) - 1
Lt = np.load("leta.npz"); gam = Lt["gam"]; tl = Lt["t"]; L1 = Lt["L1"]
# predicted line zeros: Phi(t) = 6 Gamma(1+it)(sqrt p/2pi)^(1+it) L(eta, 1+it); Re-zeros <-> Lambda^+, Im-zeros <-> Lambda^-
Phi = 6 * np.exp(loggamma(1 + 1j * tl) + (1 + 1j * tl) * math.log(math.sqrt(p) / (2 * math.pi))) * L1
def sc(f, t):
    i = np.nonzero(np.sign(f[1:]) != np.sign(f[:-1]))[0]
    return t[i] - f[i] * (t[i + 1] - t[i]) / (f[i + 1] - f[i])
pred = {"plus": sc(Phi.real, tl), "minus": sc(Phi.imag, tl)}
pred["minus"] = pred["minus"][pred["minus"] > 1e-6]
def theta_T(T):
    th = T * math.log(math.sqrt(p) / (2 * math.pi)) + float(loggamma(1 + 1j * T).imag)
    return th / math.pi
out = json.load(open("zeros_%d.json" % p)) if os.path.exists("zeros_%d.json" % p) else {}
out["N"] = N; out["n0"] = n0; out["smooth_count_40"] = theta_T(40.0) + 1
for name, (Sx, Dx) in objs.items():
    t1 = time.time()
    d = mk(Sx, Dx, name)
    rec = {}
    if name in ("plus", "minus", "cplus", "cminus", "triv"):
        base = Sx
        if np.max(np.abs(base)) == 0:
            log("%s: identically zero (S- = 0)" % name); out[name] = dict(zero=True); continue
        rec["fe"] = {str(k): v for k, v in fe_check(name, base, (1, -1)).items()}
        log("%s: FE A-independence (mpmath, A=1 vs 1.3), eps=+1: %.1e, eps=-1: %.1e" % (name, rec["fe"]["1"], rec["fe"]["-1"]))
    QRS = {}
    def qr(k):
        if k not in QRS: QRS[k] = fz.QR(d, fz.band_alpha(BANDS[k][1]))
        return QRS[k]
    def lam(s):
        s = np.atleast_1d(np.asarray(s, complex)); v = np.zeros(len(s), complex)
        ks = np.array([band_of(max(z.imag, 0)) for z in s])
        for k in set(ks.tolist()): v[ks == k] = qr(k).lam(s[ks == k])
        return v
    # grid
    G = np.full((len(SIG), len(TT)), np.nan + 0j)
    for k, (a, b) in enumerate(BANDS):
        idx = np.nonzero((TT >= a) & (TT < b))[0]
        G[:, idx] = qr(k).lam_grid(SIG, TT[idx])
    dS = np.angle(G[1:, :] / G[:-1, :]); dT = np.angle(G[:, 1:] / G[:, :-1])
    Wn = (dS[:, :-1] + dT[1:, :] - dS[:, 1:] - dT[:-1, :]) / (2 * math.pi)
    Wr = np.rint(Wn); cells = np.argwhere(Wr != 0)
    zeros = []
    for (a, b) in cells:
        s = complex(SIG[a] + 0.01, TT[b] + 0.01)
        for it in range(60):
            L0, L1d = qr(band_of(max(s.imag, 0))).lam_d([s]); st = L0[0] / L1d[0]
            if abs(st) > 0.05: st *= 0.05 / abs(st)
            s -= st
            if abs(st) < 1e-14: break
        zeros.append(dict(re=s.real, im=s.imag, mult=int(Wr[a, b]), cell=[int(a), int(b)],
                          inside=bool(SIG[a] - 1e-6 <= s.real <= SIG[a + 1] + 1e-6 and TT[b] - 1e-6 <= s.imag <= TT[b + 1] + 1e-6)))
    zeros.sort(key=lambda z: z["im"])
    # boundary winding of [0.001,1.999]x[0.001,40]
    def seg(a_, b_, h=0.004):
        m = max(2, int(math.ceil(abs(b_ - a_) / h))); return [a_ + (b_ - a_) * j / m for j in range(m)]
    x0, x1, y0, y1 = 0.001, 1.999, 0.001, 40.0
    path = [complex(x, y0) for x in seg(x0, x1)] + [complex(x1, y) for y in seg(y0, y1)] + \
           [complex(x, y1) for x in seg(x1, x0)] + [complex(x0, y) for y in seg(y1, y0)]
    path.append(path[0]); vals = lam(np.array(path))
    steps = np.angle(vals[1:] / vals[:-1]); wind = float(np.sum(steps) / (2 * math.pi))
    inrect = [z for z in zeros if x0 < z["re"] < x1 and y0 < z["im"] <= y1]
    online = [z for z in inrect if abs(z["re"] - 1) < 1e-8]
    offline = [z for z in inrect if abs(z["re"] - 1) >= 1e-8]
    rec.update(n_grid=len(zeros), winding_rect=wind, max_step=float(np.max(np.abs(steps))), n_rect=len(inrect),
               n_online=len(online), n_offline=len(offline), not_inside=sum(1 for z in zeros if not z["inside"]),
               offline=[(z["re"], z["im"]) for z in offline],
               re_range=[min(z["re"] for z in inrect), max(z["re"] for z in inrect)] if inrect else None,
               zeros=[(z["re"], z["im"]) for z in zeros])
    log("%s: grid zeros %d (not inside cell %d); box [0.001,1.999]x[0.001,40]: winding %.4f (max step %.2f), found %d: on Re s=1 %d, off %d; Re range %s"
        % (name, len(zeros), rec["not_inside"], wind, rec["max_step"], len(inrect), len(online), len(offline), rec["re_range"]))
    # the line Re s = 1: real/imaginary structure, sign changes on t step 0.002, secant refinement
    tline = 0.001 + 0.002 * np.arange(20000)
    V = lam(1.0 + 1j * tline)
    rec["central_value"] = complex(lam(np.array([1.0 + 0j]))[0]).__repr__()
    if name in ("plus", "cplus", "triv"):
        f = V.real; rec["imag_over_abs_on_line"] = float(np.max(np.abs(V.imag) / np.abs(V)))
    elif name in ("minus", "cminus"):
        f = V.imag; rec["imag_over_abs_on_line"] = float(np.max(np.abs(V.real) / np.abs(V)))
    else:
        f = None
        # phase derivative of Lambda_S on the line: d/dt arg = Re(Lambda'/Lambda)
        pd = np.zeros(len(tline))
        for k, (a, b) in enumerate(BANDS):
            m = (tline >= a) & (tline < b)
            if m.any():
                L0, L1d = qr(k).lam_d(1.0 + 1j * tline[m]); pd[m] = (L1d / L0).real
        rec["phase_deriv_min"] = float(pd.min()); rec["phase_deriv_min_at"] = float(tline[np.argmin(pd)])
        rec["n_re_ge_1"] = sum(1 for z in zeros if z["re"] >= 1 - 1e-9 and 0 < z["im"] <= 40)
        rec["zeros_re_ge_1"] = [(z["re"], z["im"]) for z in zeros if z["re"] >= 1 - 1e-9 and 0 < z["im"] <= 40]
        log("%s: min_t d/dt arg Lambda(1+it) on (0,40] = %.4g at t = %.3f; zeros with Re >= 1: %d %s" % (
            name, rec["phase_deriv_min"], rec["phase_deriv_min_at"], rec["n_re_ge_1"], rec["zeros_re_ge_1"][:6]))
        # Re and Im parts of Lambda_S on the line (= the sectors, exactly, for the eta row)
        rec["lineRe"] = sc(V.real, tline).tolist(); rec["lineIm"] = sc(V.imag, tline).tolist()
    if f is not None:
        lz = sc(f, tline)
        # refine by secant on the real function
        ref = []
        for t in lz:
            a_, b_ = t - 0.002, t + 0.002
            def g(tt):
                v = lam(np.array([1.0 + 1j * tt]))[0]
                return v.real if name in ("plus", "cplus", "triv") else v.imag
            fa, fb = g(a_), g(b_)
            if fa * fb > 0: ref.append(t); continue
            for _ in range(60):
                c = b_ - fb * (b_ - a_) / (fb - fa); fc = g(c)
                if fc * fa < 0: b_, fb = c, fc
                else: a_, fa = c, fc
                if abs(b_ - a_) < 1e-13 or fc == 0: break
            ref.append(c)
        rec["line_zeros"] = ref
        log("%s: |other part|/|Lambda| on Re s = 1: %.1e; Lambda(1) = %s; line zeros on (0,40]: %d; smooth count theta(40)/pi+1 = %.1f"
            % (name, rec["imag_over_abs_on_line"], rec["central_value"], len(ref), out["smooth_count_40"]))
        if name in ("plus", "minus"):
            P = pred[name]; P = P[P <= 40.5]
            dev = []
            for t in ref:
                j = int(np.argmin(np.abs(P - t))); dev.append((t, float(t - P[j])))
            rec["dev_pred"] = dev
            def front(tol):
                for t, e in dev:
                    if abs(e) > tol: return t
                return None
            rec["sector_front"] = {"1e-6": front(1e-6), "1e-3": front(1e-3), "1e-2": front(1e-2)}
            rec["n_pred_40"] = int(np.sum(P <= 40))
            # distance to gamma_eta (no pinning expected)
            dg = [float(np.min(np.abs(gam - t))) for t in ref]
            rec["dist_to_gamma_eta"] = dict(median=float(np.median(dg)), min=float(np.min(dg)))
            log("%s: predicted (Re/Im of 6 G_p L(eta) on Re s = 1) zeros <= 40: %d; sector front (first zero with |dev| > tol) 1e-6: %s, 1e-3: %s, 1e-2: %s; first devs %s"
                % (name, rec["n_pred_40"], rec["sector_front"]["1e-6"], rec["sector_front"]["1e-3"], rec["sector_front"]["1e-2"],
                   ["%.2f:%.1e" % x for x in dev[:6]]))
            log("%s: distance of line zeros to nearest gamma_eta: median %.3f, min %.3f (mean spacing of sector zeros %.3f)"
                % (name, rec["dist_to_gamma_eta"]["median"], rec["dist_to_gamma_eta"]["min"], 40.0 / max(1, len(ref))))
    rec["seconds"] = time.time() - t1
    out[name] = rec
    json.dump(out, open("zeros_%d.json" % p, "w"), indent=1, default=float)
    log("%s: done in %.1fs" % (name, rec["seconds"]))
# interlacing tables
def interlace(A, B, label):
    ev = sorted([(t, 0) for t in A if 0 < t <= 40] + [(t, 1) for t in B if 0 < t <= 40])
    fails = [ev[i + 1][0] for i in range(len(ev) - 1) if ev[i][1] == ev[i + 1][1]]
    gaps = [ev[i + 1][0] - ev[i][0] for i in range(len(ev) - 1)]
    ms = 40.0 / max(1, len(ev))
    j = int(np.argmin(gaps)) if gaps else 0
    r = dict(nA=sum(1 for e in ev if e[1] == 0), nB=sum(1 for e in ev if e[1] == 1), n_fail=len(fails), first_fail=fails[0] if fails else None,
             fails=fails[:40], min_gap_rel=float(min(gaps) / ms) if gaps else None, min_gap_at=float(ev[j][0]) if gaps else None)
    log("INTERLACE %s: zeros A %d, B %d; failures %d, first at %s; min gap/mean spacing %.3f at t = %.3f; failure heights %s"
        % (label, r["nA"], r["nB"], r["n_fail"], r["first_fail"], r["min_gap_rel"] or -1, r["min_gap_at"] or -1, ["%.2f" % f for f in fails[:12]]))
    return r
if "plus" in out and "minus" in out and "line_zeros" in out.get("plus", {}) and "line_zeros" in out.get("minus", {}):
    out["interlace_eta"] = interlace(out["plus"]["line_zeros"], out["minus"]["line_zeros"], "eta sectors (Lambda+, Lambda-/i)")
if "cplus" in out and "cminus" in out and "line_zeros" in out.get("cplus", {}) and "line_zeros" in out.get("cminus", {}):
    out["interlace_control"] = interlace(out["cplus"]["line_zeros"], out["cminus"]["line_zeros"], "control sectors")
json.dump(out, open("zeros_%d.json" % p, "w"), indent=1, default=float)
log("done")
