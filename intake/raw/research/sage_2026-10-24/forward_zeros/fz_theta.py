# Task 1: the cusp theta theta_S^c(t) on (0, oo): sign, sign changes, log-concavity, decay at both ends.
# Usage: sage -python fz_theta.py            (all levels, rows eta, etabar, triv) -> theta.json, theta.log
# theta_S(t) = sum_n S(n) e^{-2 pi n t/sqrt p}: direct sum for t >= 1, Fricke theta_S(t) = t^-2 theta_D(1/t) for t < 1
# (KAPPA = +1, checked here at 9 points per row). Grid: 60001 log-spaced points on [1e-4, T_END], T_END = where
# |theta| < 1e-300 (needed for Polya, task 3); the requested window (0, 40] is reported separately.
# log-concavity in t: (log theta)'' < 0; in u = log t (Polya's variable, phi(u) = theta(e^u) e^u):
# (log phi)''(u) = t^2 (log theta)''(t) + t (log theta)'(t) < 0. Derivatives analytic (term-wise), not differenced.
import sys, json, math, time
sys.path.insert(0, __file__.rsplit("/", 1)[0] if "/" in __file__ else ".")
import numpy as np
from fz_common import *
from scipy.optimize import brentq
sys.stdout.reconfigure(line_buffering=True)
T0 = time.time()
def log(*a): print("[%6.1fs]" % (time.time() - T0), *a)

def intervals(mask, x):
    """maximal runs of True in mask -> list of (x_start, x_end)."""
    out = []; i = 0; n = len(mask)
    while i < n:
        if mask[i]:
            j = i
            while j + 1 < n and mask[j + 1]: j += 1
            out.append((float(x[i]), float(x[j]))); i = j + 1
        else:
            i += 1
    return out

res = {}
for p in LEVELS:
    sq = math.sqrt(p)
    deta = load(p, "eta"); dbar = load(p, "etabar")
    same = bool(np.array_equal(deta["S"], dbar["S"]) and np.array_equal(deta["D"], dbar["D"]))
    log("p=%d: eta-bar row identical to eta row (S and D, fixed cell f=%d): %s" % (p, FIXCELL[p], same))
    for row in ("eta", "triv"):
        d = load(p, row)
        # Fricke check at real points
        ys = np.array([1.0, 1.05, 1.1, 1.2, 1.3, 1.5, 2.0, 3.0, 4.0])
        a = theta(d["S"], p, 1.0 / ys).real; b = ys ** 2 * theta(d["D"], p, ys).real
        scale = np.array([np.sum(np.abs(d["S"][1:]) * np.exp(-2 * math.pi * np.arange(1, len(d["S"])) / (y * sq))) for y in ys])
        fr = float(np.max(np.abs(a - b) / scale))      # deviation relative to the S-sum's absolute size (its rounding floor)
        frel = [float(abs(a[i] / b[i] - 1)) for i in range(len(ys))]
        n1 = int(np.nonzero(d["S"])[0][0]); n0 = int(np.nonzero(d["D"])[0][0])
        # T_END: 2 pi n1 t/sqrt p - log|S(n1)| > 690
        tend = (690 + math.log(abs(d["S"][n1]))) * sq / (2 * math.pi * n1)
        t = np.exp(np.linspace(math.log(1e-4), math.log(tend), 60001))
        sg, la, l1, l2, cond = theta_S_real(d, t, return_cond=True)
        lu2 = t ** 2 * l2 + t * l1
        # sign changes
        flips = np.nonzero(sg[1:] != sg[:-1])[0]
        roots = []
        for k in flips:
            f = lambda x: float(np.prod(theta_S_real(d, [x])[0]) * np.exp(theta_S_real(d, [x])[1][0] - la[k]))
            roots.append(brentq(f, t[k], t[k + 1], xtol=1e-14))
        win = t <= 40.0
        r = dict(p=p, row=row, n_first_S=n1, S_first=float(d["S"][n1]), n_first_D=n0, D_first=float(d["D"][n0]),
                 fricke_dev_over_abs_sum=fr, fricke_rel_by_y=dict(zip([float(y) for y in ys], frel)), t_end=tend,
                 max_cond=float(cond.max()), t_at_max_cond=float(t[np.argmax(cond)]),
                 sign_changes_all=roots, sign_changes_window=[x for x in roots if x <= 40],
                 sign_at_small_t=int(sg[0]), sign_at_large_t=int(sg[-1]),
                 min_sign=int(sg.min()),
                 logconc_t_violations_window=intervals((l2 > 0) & win, t),
                 logconc_t_violations_all=intervals(l2 > 0, t),
                 max_l2_window=float(l2[win].max()), t_at_max_l2_window=float(t[win][np.argmax(l2[win])]),
                 logconc_u_violations_all=intervals(lu2 > 0, t),
                 max_lu2_all=float(lu2.max()), t_at_max_lu2=float(t[np.argmax(lu2)]),
                 # decay: large t, -(log theta)' -> 2 pi n1/sqrt p; small t, t^2 (log theta)' -> 2 pi n0/sqrt p
                 rate_large_t_at40=float(-l1[np.searchsorted(t, 40.0)]), rate_large_t_at_tend=float(-l1[-1]),
                 rate_large_t_asym=2 * math.pi * n1 / sq,
                 rate_small_t_at_1em4=float(t[0] ** 2 * l1[0]), rate_small_t_at_1em2=float((t ** 2 * l1)[np.searchsorted(t, 1e-2)]),
                 rate_small_t_asym=2 * math.pi * n0 / sq,
                 logtheta_at=[[float(x), float(la[np.searchsorted(t, x)]), int(sg[np.searchsorted(t, x)])]
                              for x in (1e-3, 1e-2, 0.1, 0.3, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 40.0)])
        res["%d_%s" % (p, row)] = r
        log("p=%d row=%s: Fricke theta_S(1/y)=y^2 theta_D(y): max |dev|/sum|S(n)|e^{-2pi n/(y sqrt p)} = %.1e over y in [1,4]; "
            "rel dev at y=1,1.3,2: %.1e %.1e %.1e; first S n=%d (%g), first D n=%d (%g); max cancellation factor used %.3g (t=%.3g)"
            % (p, row, fr, frel[0], frel[4], frel[6], n1, d["S"][n1], n0, d["D"][n0], cond.max(), t[np.argmax(cond)]))
        log("   sign: at t=1e-4 %+d, at t=%.0f %+d, sign changes on (0,40]: %s; on (0,T_END]: %s" % (
            sg[0], tend, sg[-1], ["%.10f" % x for x in r["sign_changes_window"]], ["%.6f" % x for x in roots]))
        log("   log-concavity in t on (0,40]: violations %s; max (log th)'' = %.4g at t = %.4g" % (
            r["logconc_t_violations_window"], r["max_l2_window"], r["t_at_max_l2_window"]))
        log("   log-concavity in u=log t (phi = theta(e^u) e^u) on (0,T_END]: violations (in t) %s; max (log phi)'' = %.4g at t = %.4g" % (
            r["logconc_u_violations_all"], r["max_lu2_all"], r["t_at_max_lu2"]))
        log("   decay large t: -(log th)'(40) = %.6g, at T_END %.6g, asymptote 2 pi n1/sqrt p = %.6g" % (
            r["rate_large_t_at40"], r["rate_large_t_at_tend"], r["rate_large_t_asym"]))
        log("   decay small t: t^2 (log th)' at t=1e-2 %.6g, at 1e-4 %.6g, asymptote 2 pi n0/sqrt p = %.6g  (theta ~ %g t^-2 e^{-%.4f/t})" % (
            r["rate_small_t_at_1em2"], r["rate_small_t_at_1em4"], r["rate_small_t_asym"], d["D"][n0], r["rate_small_t_asym"]))
        log("   log|theta| at t: %s" % (" ".join("%g:%.4g(%+d)" % tuple(x) for x in r["logtheta_at"])))
json.dump(res, open("theta.json", "w"), indent=1)
log("done")
