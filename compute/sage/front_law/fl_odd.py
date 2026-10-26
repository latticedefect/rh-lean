# fl_odd.py -- POST-HOC (derived after P4 failed for Lambda- and fl_odd_probe.py showed Im E(1+it) = 0 at t = pi k/log 2 at
# every level). Two-shell edge law:  g(t) ~ t^-1 [c11 e^{-X(t+1/t)} + c14 e^{-X(t+4/t)} + c41 e^{-X(4t+1/t)} + ...], so
#   Re E(1+it) ~ 2 c11 K_it(2X) + 2(c14 + c41) cos(t log 2) K_it(4X),   Im E(1+it) ~ 2 (c14 - c41) sin(t log 2) K_it(4X).
# Delta = c14 - c41 is read from the W-odd edge g_odd(u) = (g(u) - u^-2 g(1/u))/2 at the single point u = 2 (mpmath):
#   g_odd(2) ~ (Delta/4) e^{-4X} (1 - e^{-4.5X}...)  ->  Delta = 4 g_odd(2) e^{4X} / (1 - e^{-4.5 X}).
# Then Lambda- deviations dt- = -Im E_pred / d/dt Im Phi and fronts, against measured. -> odd.json, odd.log
import sys, json, math, os; sys.dont_write_bytecode = True
import numpy as np, mpmath as mp
from scipy.interpolate import CubicSpline
from scipy.special import loggamma
import fl_common as F
out = {}; LOG = open("odd.log", "w")
def say(s): print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
def g_mp(d, u, dps=60):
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
L = F.leta(); tt = L["t"][1:]
for p in (5003, 10007, 20021, 50021, 100019):
    d = F.load(p); X = d["lam"] * d["Nr"]; M = json.load(open("main_%d.json" % p))
    with mp.workdps(60):
        go = (g_mp(d, 2) - g_mp(d, 0.5) / 4) / 2
        Delta = float(4 * go * mp.exp(4 * X) / (1 - mp.exp(-4.5 * X)))
        ge = (g_mp(d, 2) + g_mp(d, 0.5) / 4) / 2
    _, Ph = F.phi_line(p); Ph = Ph[1:]
    nrm = np.exp(-np.real(loggamma(1 + 1j * tt))); csI = CubicSpline(tt, (Ph * nrm).imag)
    sec = M["sectors"]["minus"]; P = np.array(sec["predicted"]); dev = np.array(sec["dev"]); zz = np.array(sec["zeros"])
    with mp.workdps(30):
        Kp = np.array([float(mp.re(mp.besselk(mp.mpc(0, x), 4 * X))) for x in P])
    ImE = 2 * Delta * np.sin(P * math.log(2)) * Kp * np.exp(-np.real(loggamma(1 + 1j * P)))
    pred = -ImE / csI(P, 1)
    sel = np.abs(dev) > 1e-11
    ratio = pred[sel] / dev[sel]
    fr = {}
    for tol in (1e-8, 1e-6, 1e-4, 1e-3):
        def first(v):
            b = np.nonzero(np.abs(v) > tol)[0]; return float(zz[b[0]]) if len(b) else None
        fr["%g" % tol] = dict(measured=first(dev), two_shell=first(pred))
    out[p] = dict(Delta=Delta, g_odd2=float(go), g_even2=float(ge), ratio=dict(n=int(sel.sum()), median=float(np.median(ratio)) if sel.any() else None,
                  q25=float(np.percentile(ratio, 25)) if sel.any() else None, q75=float(np.percentile(ratio, 75)) if sel.any() else None,
                  within2=int(np.sum((ratio > 0.5) & (ratio < 2))) if sel.any() else 0), fronts=fr, fourX=4 * X)
    say("p=%6d 4X=%.2f: Delta = c14 - c41 = %.5g (g_odd(2) = %.3e, g_even(2) = %.3e); Lambda- pred/measured over %d zeros with |dev|>1e-11: median %s, IQR %s..%s, within x2: %d"
        % (p, 4 * X, Delta, float(go), float(ge), sel.sum(), out[p]["ratio"]["median"], out[p]["ratio"]["q25"], out[p]["ratio"]["q75"], out[p]["ratio"]["within2"]))
    for tol, v in fr.items(): say("    Lambda- front at %s: measured %s | two-shell law %s" % (tol, v["measured"], v["two_shell"]))
json.dump(out, open("odd.json", "w"), indent=1)
