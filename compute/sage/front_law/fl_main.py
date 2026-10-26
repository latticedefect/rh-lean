# fl_main.py p -- parts P1 (gate), P2 (first-order displacement identity), P3 (edge theta = C t^-k e^{-X(t+1/t)}), P4 (fronts)
# at one level.  -> main_<p>.json, main_<p>.log
import sys, os, json, math, time
sys.dont_write_bytecode = True
import numpy as np, mpmath as mp
from scipy.interpolate import CubicSpline
from scipy.special import loggamma
from scipy.optimize import brentq
import fl_common as F, fz_common as fz
p = int(sys.argv[1]); T0 = time.time()
LOG = open("main_%d.log" % p, "w")
def log(*a):
    s = "[p=%d %6.1fs] " % (p, time.time() - T0) + " ".join(str(x) for x in a); print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
d = F.load(p); lam = d["lam"]; Nr = d["Nr"]; X = lam * Nr      # X = 2 pi sqrt(p)/108
out = dict(p=p, N=d["N"], n0=d["n0"], X=X, twoX=2 * X)
log("N = %d, n0 = %d, NMAX = %d, X = 2 pi sqrt p/108 = %.4f, 2X = %.4f, register front 8 sqrt p/108 = %.3f" % (d["N"], d["n0"], d["NMAX"], X, 2 * X, 8 * math.sqrt(p) / 108))

# ---------------- P3: the edge theta
tg = np.exp(np.linspace(math.log(0.2), math.log(5.0), 81))
g = F.g_edge(d, tg + 0j)
log("g imaginary part max %.1e (real t)" % np.max(np.abs(g.imag)))
g = g.real
h = g * np.exp(X * (tg + 1 / tg))                       # = C t^-k if the product form holds
i1 = np.argmin(np.abs(tg - 1.0))
C = float(F.g_edge(d, np.array([1.0 + 0j]))[0].real * math.exp(2 * X))
eps_ = 1e-3
hp = F.g_edge(d, np.array([1 + eps_ + 0j, 1 - eps_ + 0j])).real * np.exp(X * (np.array([1 + eps_, 1 - eps_]) + 1 / np.array([1 + eps_, 1 - eps_])))
k = float(-(math.log(abs(hp[0])) - math.log(abs(hp[1]))) / (math.log(1 + eps_) - math.log(1 - eps_)))
r = np.log(np.abs(h)) - np.log(abs(C) * tg ** (-k))
sgn_const = bool(np.all(np.sign(g) == np.sign(C)))
m3 = (tg >= 1 / 3 - 1e-9) & (tg <= 3 + 1e-9)
log("P3: C = g(1) e^{2X} = %.6g, k = %.4f (read at t = 1); g one sign on [0.2, 5]: %s; max |r| on [1/3,3] = %.3f, on [1/5,5] = %.3f"
    % (C, k, sgn_const, np.max(np.abs(r[m3])), np.max(np.abs(r))))
log("    h(t) t^k / C at t = 0.2, 1/3, 0.5, 2, 3, 5: " + " ".join("%.3f" % (h[np.argmin(np.abs(tg - x))] * x ** k / C) for x in (0.2, 1 / 3, 0.5, 2, 3, 5)))
out.update(C=C, k=k, g_one_sign=sgn_const, r_max_13=float(np.max(np.abs(r[m3]))), r_max_15=float(np.max(np.abs(r))),
           g_t=tg.tolist(), g=g.tolist(), r=r.tolist())

def EK(s):
    """Mellin of C t^-k e^{-X(t+1/t)}: 2 C K_{s-k}(2X)."""
    with mp.workdps(30):
        return complex(2 * C * mp.besselk(mp.mpc(s) - k, 2 * X))

# ---------------- P1: E(1+it) three ways at a few heights
P1 = []
qrs = {}
for t in (0.5, 4.0, 9.0, 15.0, 22.0, 30.0):
    s = 1 + 1j * t
    e_edge = F.E_line(d, np.array([t]))[0]
    _, ph = F.phi_line(p, np.array([t]))
    hi = 5 * math.ceil((t + 0.01) / 5)
    if hi not in qrs: qrs[hi] = fz.QR(d, F.band_alpha(hi))
    lamS = qrs[hi].lam(s)[0]
    rec = dict(t=t, E_edge=[e_edge.real, e_edge.imag], E_qr=[(lamS - ph[0]).real, (lamS - ph[0]).imag], absPhi=abs(ph[0]))
    if p in (167, 1013, 5003, 10007) or t <= 9:
        try:
            el = F.lean_E_mp(d, s); rec["E_lean_mp"] = [el.real, el.imag]
        except Exception as ex:
            rec["E_lean_mp"] = None; log("lean mp failed", ex)
    P1.append(rec)
    msg = "P1 t=%5.1f E_edge %+.10e%+.10ej | Lam_S(QR)-Phi rel diff %.1e" % (t, e_edge.real, e_edge.imag, abs(lamS - ph[0] - e_edge) / abs(e_edge))
    if rec.get("E_lean_mp"): msg += " | Lean 3-piece (mpmath) rel diff %.1e" % (abs(complex(*rec["E_lean_mp"]) - e_edge) / abs(e_edge))
    msg += " | |E|/|Phi| = %.2e | E_K rel diff %.2e" % (abs(e_edge) / abs(ph[0]), abs(EK(s) - e_edge) / abs(e_edge))
    log(msg)
out["P1"] = P1

# ---------------- line data
L = F.leta(); tt = L["t"][1:]                      # step 0.001, t in (0, 40.6]
_, Ph = F.phi_line(p)
Ph = Ph[1:]
nrm = np.exp(-np.real(loggamma(1 + 1j * tt)))      # divide by |Gamma(1+it)|
Pt = Ph * nrm
csR = CubicSpline(tt, Pt.real); csI = CubicSpline(tt, Pt.imag)
PR = np.array([z for z in csR.roots(extrapolate=False) if 1e-6 < z <= 40.3])
PI = np.array([z for z in csI.roots(extrapolate=False) if 1e-6 < z <= 40.3])
# phase velocity phi'(t) = d/dt arg Phi(1+it)
ph_unw = np.unwrap(np.angle(Pt)); csA = CubicSpline(tt, ph_unw)

# measured sector zeros
if p in F.OLD:
    Z = json.load(open(os.path.join(F.SS, "zeros_%d.json" % p)))
    zp = np.array(Z["plus"]["line_zeros"]); zm = np.array(Z["minus"]["line_zeros"])
    zsrc = "exp_sector_split/zeros_%d.json (QR + Newton)" % p
else:
    # recompute: zeros of Re / Im Lambda_S(1+it) by QR on bands, sign changes on step 0.004, brentq
    zp = []; zm = []
    for lo in range(0, 40, 5):
        hi = lo + 5
        q = fz.QR(d, F.band_alpha(hi + 0.5))
        tq = np.arange(max(lo, 0.002), hi + 1e-9, 0.004)
        v = q.lam(1 + 1j * tq) * np.exp(-np.real(loggamma(1 + 1j * tq)))
        for arr, part in ((zp, np.real), (zm, np.imag)):
            y = part(v)
            for i in np.nonzero(np.sign(y[:-1]) * np.sign(y[1:]) < 0)[0]:
                f = lambda x: part(q.lam(1 + 1j * x)[0] * math.exp(-float(np.real(loggamma(1 + 1j * x)))))
                arr.append(brentq(f, tq[i], tq[i + 1], xtol=1e-14, rtol=1e-15))
    zp = np.array(sorted(set(np.round(zp, 12)))); zm = np.array(sorted(set(np.round(zm, 12))))
    zp = zp[zp <= 40.3]; zm = zm[(zm <= 40.3) & (zm > 1e-6)]
    zsrc = "recomputed here (QR on 8 bands, step 0.004, brentq)"
log("zeros: Lambda+ %d (predicted %d), Lambda- %d (predicted %d); source %s" % (len(zp), len(PR), len(zm), len(PI), zsrc))

# exact E at the predicted zeros (edge Mellin) and the Bessel form
def E_at(ts, sigma=1.0):
    return F.E_line(d, np.asarray(ts), sigma=sigma)
res = {}
for name, P, zz, part, cs in (("plus", PR, zp, np.real, csR), ("minus", PI, zm, np.imag, csI)):
    n = min(len(P), len(zz))
    idx = [int(np.argmin(np.abs(P - z))) for z in zz]
    one2one = len(set(idx)) == len(idx)
    Pm = P[idx]; dev = zz - Pm
    nr = np.exp(-np.real(loggamma(1 + 1j * Pm)))
    Eex = E_at(Pm) * nr
    EKv = np.array([EK(1 + 1j * x) for x in Pm]) * nr
    der = cs(Pm, 1)
    pred = -part(Eex) / der; predK = -part(EKv) / der
    vel = csA(Pm, 1)
    sel = (np.abs(dev) > 1e-10) & (np.abs(dev) < 1e-3)
    ratio = pred[sel] / dev[sel]
    fr = {}
    for tol in (1e-8, 1e-6, 1e-4, 1e-3, 1e-2):
        def first(v):
            b = np.nonzero(np.abs(v) > tol)[0]; return float(zz[b[0]]) if len(b) else None
        fr["%g" % tol] = dict(measured=first(dev), pred_exactE=first(pred), pred_bessel=first(predK))
    res[name] = dict(n=len(zz), one_to_one=one2one, zeros=zz.tolist(), predicted=Pm.tolist(), dev=dev.tolist(),
                     pred_exact=pred.tolist(), pred_bessel=predK.tolist(), phase_velocity=vel.tolist(),
                     ratio_exact=dict(n=int(sel.sum()), min=float(ratio.min()) if sel.any() else None, max=float(ratio.max()) if sel.any() else None,
                                      median=float(np.median(ratio)) if sel.any() else None),
                     fronts=fr, max_dev=float(np.max(np.abs(dev))))
    log("P2 %-5s: %d zeros, one-to-one %s; pred(exact E)/measured over %d zeros with 1e-10<|dev|<1e-3: min %.4f median %.4f max %.4f"
        % (name, len(zz), one2one, sel.sum(), ratio.min() if sel.any() else np.nan, np.median(ratio) if sel.any() else np.nan, ratio.max() if sel.any() else np.nan))
    selK = (np.abs(dev) > 1e-10)
    rK = predK[selK] / dev[selK]
    if len(rK) == 0: rK = np.array([np.nan])
    log("    Bessel form: predK/measured median %.3f, IQR %.3f..%.3f, |log10 ratio| <= 0.3 for %d/%d" % (
        np.median(rK), np.percentile(rK, 25), np.percentile(rK, 75), int(np.sum(np.abs(np.log10(np.abs(rK))) <= 0.3)), len(rK)))
    for tol, v in fr.items():
        log("    front at %s: measured %s | exact-E prediction %s | Bessel prediction %s" % (tol, v["measured"], v["pred_exactE"], v["pred_bessel"]))
out["sectors"] = res

# ---------------- (F2) |F - L| = |E| / (6 |X_s^s Gamma(s)|), X_s = sqrt p/2pi, on sigma = 1/2 and 1
F2 = {}
tg2 = np.arange(0.01, 40.31, 0.02)
for sigma in (0.5, 1.0):
    s = sigma + 1j * tg2
    den = 6 * np.abs(np.exp(loggamma(s) + s * math.log(math.sqrt(p) / (2 * math.pi))))
    Ee = np.abs(E_at(tg2, sigma=sigma)) / den
    EKs = np.array([abs(EK(complex(sigma, x))) for x in tg2[::5]]) / den[::5]
    rec = {}
    for tol in (1e-9, 1e-6, 1e-3):
        b = np.nonzero(Ee > tol)[0]; bK = np.nonzero(EKs > tol)[0]
        rec["%g" % tol] = dict(exactE=float(tg2[b[0]]) if len(b) else None, bessel=float(tg2[::5][bK[0]]) if len(bK) else None)
    F2["%g" % sigma] = rec
    log("F2 sigma=%.1f: first t with |F-L| > tol: " % sigma + "; ".join("%s: exact %s, Bessel %s" % (k_, v["exactE"], v["bessel"]) for k_, v in rec.items()))
out["F2"] = F2

# ---------------- saturation: max relative error |E/Phi| below and above 2X
rel = np.abs(E_at(tt[::20])) / np.abs(Ph[::20])
tq = tt[::20]
out["rel_err_curve"] = dict(t=tq.tolist(), rel=rel.tolist())
for a_, b_ in ((0, X), (X, 2 * X), (2 * X, 3 * X), (3 * X, 40.6)):
    m = (tq >= a_) & (tq < b_)
    if m.any(): log("|E/Phi| on [%.1f, %.1f): min %.2e max %.2e" % (a_, b_, rel[m].min(), rel[m].max()))
json.dump(out, open("main_%d.json" % p, "w"))
log("done")
