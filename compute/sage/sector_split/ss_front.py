# ss_front.py -- sector fronts with spline-refined predicted zeros (part A).  Predicted zeros of Lambda+ (resp. Lambda-/i) on
# Re s = 1: zeros of Re (resp. Im) of Phi(t) = 6 Gamma(1+it) (sqrt p/2pi)^(1+it) L(eta, 1+it) (PARI values, step 0.001),
# located by a cubic spline (interpolation error ~1e-12 at this step).  Also: |Lambda+(1+it) - Re Lambda_S(1+it)| check via the
# zero lists of ss_zeros (row.lineRe vs plus.line_zeros).   -> front.json, front.log
import json, math, numpy as np
from scipy.interpolate import CubicSpline
from scipy.special import loggamma
Lt = np.load("leta.npz"); tl = Lt["t"]; L1 = Lt["L1"]; gam = Lt["gam"]
out = {}; log = open("front.log", "w")
def say(s): print(s); log.write(s + "\n")
for p in (167, 1013, 5003, 20021, 50021):
    try: Z = json.load(open("zeros_%d.json" % p))
    except Exception: continue
    Phi = 6 * np.exp(loggamma(1 + 1j * tl) + (1 + 1j * tl) * math.log(math.sqrt(p) / (2 * math.pi))) * L1
    # normalise the fast-decaying Gamma modulus out (zeros unchanged): divide by |Gamma(1+it)|
    Phi = Phi / np.abs(np.exp(loggamma(1 + 1j * tl)))
    rec = {}
    for o, part in (("plus", Phi.real), ("minus", Phi.imag)):
        if o not in Z or "line_zeros" not in Z[o]: continue
        cs = CubicSpline(tl, part); P = np.array([r for r in cs.roots(extrapolate=False) if 1e-6 < r <= 40.5])
        z = np.array(Z[o]["line_zeros"])
        dev = np.array([z_ - P[np.argmin(np.abs(P - z_))] for z_ in z])
        fr = {}
        for tol in (1e-8, 1e-6, 1e-4, 1e-3, 1e-2, 1e-1):
            bad = np.nonzero(np.abs(dev) > tol)[0]
            fr["%g" % tol] = float(z[bad[0]]) if len(bad) else None
        # one-to-one?
        nn = [int(np.argmin(np.abs(P - z_))) for z_ in z]
        rec[o] = dict(n_zeros=len(z), n_pred=int(np.sum(P <= 40)), one_to_one=len(set(nn)) == len(nn), front=fr,
                      dev_first5=[float(d) for d in dev[:5]], max_dev=float(np.max(np.abs(dev))), median_dev_below_10=float(np.median(np.abs(dev[z < 10]))))
        say("p=%5d %-5s: zeros %d, predicted %d, one-to-one %s; first height with |dev| > tol: %s; |dev| median (t<10) %.1e, max %.1e"
            % (p, o, len(z), rec[o]["n_pred"], rec[o]["one_to_one"], ", ".join("%s:%s" % (k, ("%.2f" % v) if v is not None else "none") for k, v in fr.items()),
               rec[o]["median_dev_below_10"], rec[o]["max_dev"]))
    if "row" in Z and "lineRe" in Z["row"] and "plus" in Z and "line_zeros" in Z["plus"]:
        a = np.array(Z["row"]["lineRe"]); b = np.array(Z["plus"]["line_zeros"]); c = np.array(Z["row"]["lineIm"]); d = np.array(Z["minus"]["line_zeros"])
        if len(a) == len(b) and len(c) == len(d):
            rec["lineRe_vs_plus"] = float(np.max(np.abs(a - b))); rec["lineIm_vs_minus"] = float(np.max(np.abs(c - d)))
            say("p=%5d: zeros of Re Lambda_S(1+it) vs Lambda+ zeros: max diff %.1e; Im Lambda_S vs Lambda-/i: %.1e (step-0.002 interpolation on the row side)" % (p, rec["lineRe_vs_plus"], rec["lineIm_vs_minus"]))
        else:
            say("p=%5d: count mismatch Re/plus %d/%d Im/minus %d/%d" % (p, len(a), len(b), len(c), len(d)))
    out[p] = rec
json.dump(out, open("front.json", "w"), indent=1)
