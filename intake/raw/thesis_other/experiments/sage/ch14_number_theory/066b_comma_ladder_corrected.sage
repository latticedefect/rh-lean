#!/usr/bin/env sage
# =============================================================================
# 066b: THE COMMA LADDER, CORRECTED ESTIMATOR — the 066 artifact removed.
#
# 066 v2's verdict was blocked by its own data: the measured "masses"
# converged to Lambda-STABLE plateaus scaling as delta^{-3} — exactly the
# curvature of the 1/u pole background (rho ~ 1/u => rho'' ~ 2/u^3)
# leaking through the LINEAR baseline at O(hw^3), negative for a convex
# background. (The caps/prune controls passed at 1e-12 — the estimator,
# not the orbit sums.) THE FIX:
#  * proportional windows hw = delta/5 (uniform relative curvature load);
#  * QUADRATIC baseline: fit a + b t + c t^2 on the two rings
#    t in [hw, 3hw], subtract its integral over |t| < hw — kills rho''
#    exactly, residue O(hw^5 rho'''');
#  * DISCRIMINATING CONTROLS (registered): (C1) hw-sweep at the
#    Pythagorean comma — artifact ~ hw^3, true atom hw-independent;
#    (C2) no-comma control lags (0.0300, 0.0800) — must read ~ 0.
# REGISTERED PREDICTIONS (unchanged from 066): P1 collapse, P2 tail ~ -2,
# P3 S-uniformity; kill branches as named.
# =============================================================================
import numpy as np
import json, os, time
from scipy.special import sici
from itertools import product as iproduct

OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(12)
LOG2, LOG3, LOG5 = np.log(2.0), np.log(3.0), np.log(5.0)
NCPU = 11

def Si(x):
    return sici(x)[0]

def Ew(p, m, wmax):
    out = []
    if m != 0:
        om = min(m, 0)
        out.append((-om-1, -float(p)**om))
        w0 = -om
    else:
        out.append((-1, 1.0/(p-1)))
        w0 = 0
    w = w0
    while w <= wmax:
        out.append((w, (1.0-1.0/p)*float(p)**(-w)))
        w += 1
    return out

def orbit_rungs_gen(exps, places, wmaxs, PR=1e-14):
    rungs = [(1.0, 1.0)]
    for (p, m, wm) in zip(places, exps, wmaxs):
        new = []
        for (w, e) in Ew(p, m, wm):
            pw = float(p)**w
            for (T0, wt0) in rungs:
                wt = wt0*e
                if abs(wt)*max(T0*pw, 1.0) < PR:
                    continue
                new.append((T0*pw, wt))
        rungs = new
    return rungs

def T_density_gen(u, Lam, places, caps, wmaxs, qlogmax):
    eu = np.exp(u); A = Lam*np.exp(-u)
    tot = np.zeros_like(u)
    ranges = [range(-c, c+1) for c in caps]
    for exps in iproduct(*ranges):
        lq = sum(m*np.log(p) for (p, m) in zip(places, exps))
        if abs(lq) > qlogmax:
            continue
        Q = float(np.exp(lq))
        rungs = orbit_rungs_gen(exps, places, wmaxs)
        if not rungs:
            continue
        Ts = np.array([r[0] for r in rungs])
        Ws = np.array([r[1] for r in rungs])
        for s in (+1.0, -1.0):
            c = np.abs(Q - s*eu)
            small = c < 1e-13
            cs = np.where(small, 1.0, c)
            args = 2*np.pi*Lam*Ts[:, None]*(cs*A)[None, :]
            vals = Si(args)/cs[None, :]
            lim = 2*np.pi*Lam*Ts[:, None]*A[None, :]
            vals = np.where(small[None, :], lim, vals)
            tot += 2.0*(Ws @ vals)
    return eu*tot/np.pi

def panels_sym(c0, span, base, depth=30):
    pts = set([c0-span, c0+span])
    for bpt in np.arange(c0-span, c0+span+1e-12, base):
        pts.add(float(bpt))
    for i in range(1, depth+1):
        d = base*(0.5**i)
        for sgn in (+1, -1):
            pts.add(float(c0 + sgn*d))
        if d < 1e-11:
            break
    e = np.array(sorted(pts))
    mid = (e[1:]+e[:-1])/2; half = (e[1:]-e[:-1])/2
    keep = half > 1e-15
    un = (mid[keep][:, None] + half[keep][:, None]*GLN[None, :]).ravel()
    wn = (half[keep][:, None]*GLW[None, :]).ravel()
    return un, wn

def atom_mass_q(c0, Lam, places, caps, wmaxs, qlogmax, hw):
    """quadratic-baseline atom: fit a + b t + c t^2 on |t| in [hw, 3hw],
    atom = (window mass) - (integral of the fit over |t| < hw)."""
    ua, wa = panels_sym(c0, 3.2*hw, hw/3.0)
    Ta = T_density_gen(ua, Lam, places, caps, wmaxs, qlogmax)
    t = ua - c0
    inw = np.abs(t) < hw
    ring = (np.abs(t) >= hw) & (np.abs(t) <= 3*hw)
    A = np.vstack([np.ones(np.sum(ring)), t[ring], t[ring]**2]).T
    Wr = wa[ring]
    coef, _, _, _ = np.linalg.lstsq(A*np.sqrt(Wr)[:, None],
                                    Ta[ring]*np.sqrt(Wr), rcond=None)
    mass = float(np.sum(wa[inw]*Ta[inw]))
    basefit = float(coef[0]*2*hw + coef[2]*(2.0/3.0)*hw**3)
    return mass - basefit

print("="*74)
print("066b (11-core): THE COMMA LADDER — corrected estimator")
print("="*74)

commas23 = []
for a in range(-30, 31):
    for b in range(-20, 21):
        if a == 0 and b == 0:
            continue
        lag = a*LOG2 + b*LOG3
        if 0.008 < lag < 0.45:
            commas23.append((lag, a, b))
commas23.sort()
kept = []
for (lag, a, b) in commas23:
    near = [x for x in commas23 if x[:1] != (lag,) and abs(x[0]-lag) < 0.0075]
    if not near and max(abs(a), abs(b)) <= 21:
        kept.append((lag, a, b))

LAMS = [16.0, 32.0, 64.0, 128.0, 256.0]
CAPS23, WMAX23, QL23 = (14, 9), (44, 28), 5.3
LAMS5 = [32.0, 64.0, 128.0]
COMMAS235 = [("16/15", (4, -1, -1)), ("81/80", (-4, 4, -1))]
CAPS235, WMAX235, QL235 = (9, 6, 4), (30, 18, 12), 4.5
PYTH = float(19*LOG2 - 12*LOG3)  # |lag| of the Pythagorean comma... sign:
PYTH = abs(PYTH)

TASKS = []
for (lag, a, b) in kept:
    hw = min(0.003, lag/5.0)
    for Lam in LAMS:
        TASKS.append(("23", "%d,%d" % (a, b), float(lag), float(Lam), float(hw)))
for (name, (a, b, c)) in COMMAS235:
    lag = abs(a*LOG2 + b*LOG3 + c*LOG5)
    hw = min(0.003, lag/5.0)
    for Lam in LAMS5:
        TASKS.append(("235", name, float(lag), float(Lam), float(hw)))
# C1: hw-sweep at the Pythagorean comma (artifact ~ hw^3; atom hw-stable)
for hw in (PYTH/5.0, PYTH/8.0, PYTH/12.0):
    TASKS.append(("23", "hw:%.5f" % hw, float(abs(19*LOG2-12*LOG3)), 64.0, float(hw)))
# C2: no-comma control lags (pure background; must read ~ 0)
for u0 in (0.0300, 0.0800):
    TASKS.append(("23", "ctl:%.3f" % u0, float(u0), 64.0, float(u0/5.0)))
print("\n%d tasks across %d cores" % (len(TASKS), NCPU))

@parallel(ncpus=NCPU)
def work(kind, key, lag, Lam, hw):
    if kind == "23":
        return atom_mass_q(lag, Lam, (2, 3), CAPS23, WMAX23, QL23, hw)
    return atom_mass_q(lag, Lam, (2, 3, 5), CAPS235, WMAX235, QL235, hw)

t0 = time.time()
RES = {}
for (inp, out) in work(TASKS):
    a = inp[0]
    RES[(a[0], a[1], a[3], a[4])] = float(out)
print("[parallel sweep: %.0f s]" % (time.time() - t0))

print("\nPART B' — corrected comma masses   [places {2,3}]")
print("   orbit            lag     | " + "  ".join("Lam=%-4d" % L for L in LAMS))
M = {}
for (lag, a, b) in kept:
    key = "%d,%d" % (a, b)
    hw = min(0.003, lag/5.0)
    row = [RES[("23", key, L, hw)] for L in LAMS]
    M[(a, b)] = (lag, row)
    print("   2^%+03d 3^%+03d  %.5f | " % (a, b, lag) +
          "  ".join("%+9.2e" % v for v in row))

print("\nCONTROLS:")
print("   C1 hw-sweep at the Pythagorean comma (Lam=64):")
for hw in (PYTH/5.0, PYTH/8.0, PYTH/12.0):
    print("      hw = %.5f : M = %+9.3e" % (hw, RES[("23", "hw:%.5f" % hw,
                                                     64.0, hw)]))
print("   C2 no-comma lags (Lam=64, must be ~0):")
for u0 in (0.0300, 0.0800):
    print("      u0 = %.3f : M = %+9.3e" % (u0, RES[("23", "ctl:%.3f" % u0,
                                                     64.0, u0/5.0)]))

print("\nPART C' — the collapse on the corrected data")
pts = []
for (key, (lag, row)) in M.items():
    for (Lam, v) in zip(LAMS, row):
        if abs(v) > 1e-11:
            pts.append((lag, Lam, abs(v)))
def collapse_scatter(beta):
    xs = np.array([np.log(L**beta*lag) for (lag, L, v) in pts])
    ys = np.array([np.log(v) for (lag, L, v) in pts])
    o = np.argsort(xs); xs, ys = xs[o], ys[o]
    nb = 12
    edges = np.linspace(xs[0]-1e-9, xs[-1]+1e-9, nb+1)
    dev = []
    for k in range(nb):
        sel = (xs >= edges[k]) & (xs < edges[k+1])
        if np.sum(sel) >= 2:
            dev += list(ys[sel] - np.median(ys[sel]))
    return float(np.sqrt(np.mean(np.array(dev)**2))) if dev else np.inf
betas = np.arange(0.2, 2.81, 0.2)
scs = [collapse_scatter(b) for b in betas]
for (b, s) in zip(betas, scs):
    print("   beta %.1f : scatter %.4f" % (b, s))
bstar = float(betas[int(np.argmin(scs))])
betas2 = np.arange(max(0.05, bstar-0.18), bstar+0.181, 0.06)
scs2 = [collapse_scatter(b) for b in betas2]
bstar = float(betas2[int(np.argmin(scs2))])
print("   => beta* = %.2f  (scatter %.4f)" % (bstar, min(scs2)))
xs = np.array([np.log(L**bstar*lag) for (lag, L, v) in pts])
ys = np.array([np.log(v) for (lag, L, v) in pts])
hi = xs > np.median(xs)
if np.sum(hi) > 3:
    tail = np.polyfit(xs[hi], ys[hi], 1)
    print("   master tail exponent: %.3f   [P2: ~ -2]" % tail[0])
else:
    tail = [np.nan]

print("\nPART D' — S-uniformity")
pts5 = []
for (name, (a, b, c)) in COMMAS235:
    lag = abs(a*LOG2 + b*LOG3 + c*LOG5)
    hw = min(0.003, lag/5.0)
    row = [RES[("235", name, L, hw)] for L in LAMS5]
    print("   %-6s lag %.5f | " % (name, lag) +
          "  ".join("%+9.2e" % v for v in row))
    for (Lam, v) in zip(LAMS5, row):
        if abs(v) > 1e-11:
            pts5.append((lag, Lam, abs(v)))
if pts5:
    xs5 = np.array([np.log(L**bstar*lag) for (lag, L, v) in pts5])
    ys5 = np.array([np.log(v) for (lag, L, v) in pts5])
    devs = []
    for (x5, y5) in zip(xs5, ys5):
        sel = np.abs(xs - x5) < 0.8
        if np.sum(sel) >= 2:
            devs.append(y5 - np.median(ys[sel]))
    if devs:
        print("   {2,3,5} deviation from the {2,3} master: rms %.3f, max %.3f"
              % (float(np.sqrt(np.mean(np.array(devs)**2))),
                 float(np.max(np.abs(devs)))))

json.dump({"commas23": {("%d,%d" % k): {"lag": float(M[k][0]),
                                        "M": [float(x) for x in M[k][1]]}
                        for k in M},
           "Lams": [float(L) for L in LAMS],
           "beta_star": float(bstar),
           "tail": float(tail[0]) if not np.isnan(tail[0]) else None,
           "scatter": float(min(scs2))},
          open(os.path.join(OUT, "066b_comma_ladder.json"), "w"), indent=1)
print("\n[JSON -> _out/066b_comma_ladder.json]")
