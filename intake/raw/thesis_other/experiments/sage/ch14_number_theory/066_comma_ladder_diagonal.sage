#!/usr/bin/env sage
# =============================================================================
# 066: THE COMMA LADDER AT THE DIAGONAL — the swing at the inch's address.
# (v2: 11-core @parallel per the 034f/034g multicore discipline; orbit-range
#  prune |log Q| <= QLOGMAX with a no-prune spot control; tightened panels.)
#
# §15.4 located the open limit's only non-effective region on the DIAGONAL;
# §15.2.1 isolated the density side's one non-explicit term as R_mix(Λ, S) —
# the un-telescoped mass of MIXED orbits = the near-zero S-unit lags = the
# COMMAS (receipt 048's commensuration objects: Pythagorean 3^12/2^19 at
# lag 0.01345, syntonic 81/80 at 0.01242, limma 256/243 at 0.05350...).
#
# REGISTERED PREDICTIONS:
#  P1 (collapse): comma masses M(orbit; Λ) collapse onto ONE master
#     function of x = Λ^β·δ (δ = lag), β by collapse-scatter minimization.
#  P2 (tail): master tail exponent ~ −2 (the Si-tail/059 exponent).
#  P3 (S-uniformity): the {2,3,5} commas lie ON the {2,3} master curve.
#  KILL: no collapse / S-dependent master — R_mix genuinely non-uniform.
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
        Es = Ew(p, m, wm)
        for (w, e) in Es:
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

def local_panels(c0, span=0.009, base=0.002, depth=30):
    pts = set([c0-span, c0+span])
    for bpt in np.arange(c0-span, c0+span+1e-12, base):
        pts.add(float(bpt))
    for i in range(1, depth+1):
        d = base*(0.5**i)
        for sgn in (+1, -1):
            pts.add(float(c0 + sgn*d))
        if d < 1e-10:
            break
    e = np.array(sorted(pts))
    mid = (e[1:]+e[:-1])/2; half = (e[1:]-e[:-1])/2
    keep = half > 1e-14
    un = (mid[keep][:, None] + half[keep][:, None]*GLN[None, :]).ravel()
    wn = (half[keep][:, None]*GLW[None, :]).ravel()
    return un, wn

def atom_mass(c0, Lam, places, caps, wmaxs, qlogmax, hw=0.003):
    ua, wa = local_panels(c0)
    Ta = T_density_gen(ua, Lam, places, caps, wmaxs, qlogmax)
    m = np.abs(ua - c0) < hw
    mb = (np.abs(ua - c0) >= hw) & (np.abs(ua - c0) < 2*hw)
    mass = float(np.sum(wa[m]*Ta[m]))
    base = float(np.sum(wa[m])*np.sum(wa[mb]*Ta[mb])/max(np.sum(wa[mb]), 1e-300))
    return mass - base

print("="*74)
print("066 (v2, %d-core): THE COMMA LADDER AT THE DIAGONAL" % NCPU)
print("="*74)

# ---------------- PART A: the comma ledger ----------------------------------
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
print("\nPART A — {2,3} commas kept (isolated):")
for (lag, a, b) in kept:
    print("   2^%+03d 3^%+03d : lag = %.5f" % (a, b, lag))

LAMS = [16.0, 32.0, 64.0, 128.0, 256.0]
CAPS23, WMAX23, QL23 = (14, 9), (44, 28), 5.3
LAMS5 = [32.0, 64.0, 128.0]
COMMAS235 = [("16/15", (4, -1, -1)), ("81/80", (-4, 4, -1))]
CAPS235, WMAX235, QL235 = (9, 6, 4), (30, 18, 12), 4.5

# ---------------- the parallel task list -------------------------------------
TASKS = []
for (lag, a, b) in kept:
    for Lam in LAMS:
        TASKS.append(("23", "%d,%d" % (a, b), float(lag), float(Lam)))
for (name, (a, b, c)) in COMMAS235:
    lag = abs(a*LOG2 + b*LOG3 + c*LOG5)
    for Lam in LAMS5:
        TASKS.append(("235", name, float(lag), float(Lam)))
# controls: cap-stability (deep rungs) + prune-stability (wide Q-range)
TASKS.append(("ctl_caps", "-3,2", float(np.log(9.0/8.0)), 64.0))
TASKS.append(("ctl_prune", "-3,2", float(np.log(9.0/8.0)), 64.0))
print("\n%d tasks across %d cores" % (len(TASKS), NCPU))

@parallel(ncpus=NCPU)
def work(kind, key, lag, Lam):
    if kind == "23":
        return atom_mass(lag, Lam, (2, 3), CAPS23, WMAX23, QL23)
    if kind == "235":
        return atom_mass(lag, Lam, (2, 3, 5), CAPS235, WMAX235, QL235)
    if kind == "ctl_caps":
        return atom_mass(lag, Lam, (2, 3), (17, 11), (54, 36), QL23)
    if kind == "ctl_prune":
        return atom_mass(lag, Lam, (2, 3), CAPS23, WMAX23, 12.0)
    return None

t0 = time.time()
RES = {}
for (inp, out) in work(TASKS):
    args = inp[0]
    RES[(args[0], args[1], args[3])] = float(out)
print("[parallel sweep: %.0f s]" % (time.time() - t0))

# ---------------- PART B: the table ------------------------------------------
print("\nPART B — comma atom masses M(orbit; Lambda)   [places {2,3}]")
print("   orbit            lag     | " + "  ".join("Lam=%-4d" % L for L in LAMS))
M = {}
for (lag, a, b) in kept:
    key = "%d,%d" % (a, b)
    row = [RES[("23", key, L)] for L in LAMS]
    M[(a, b)] = (lag, row)
    print("   2^%+03d 3^%+03d  %.5f | " % (a, b, lag) +
          "  ".join("%+9.2e" % v for v in row))
ref = M[(-3, 2)][1][LAMS.index(64.0)]
print("   controls at 9/8, Lam=64: std %.4e | deep-caps %.4e (dev %.1e)"
      % (ref, RES[("ctl_caps", "-3,2", 64.0)],
         abs(RES[("ctl_caps", "-3,2", 64.0)] - ref)))
print("                            | wide-Q %.4e (dev %.1e)"
      % (RES[("ctl_prune", "-3,2", 64.0)],
         abs(RES[("ctl_prune", "-3,2", 64.0)] - ref)))

# ---------------- PART C: the scaling collapse --------------------------------
print("\nPART C — the collapse: M vs x = Lambda^beta * delta")
pts = []
for (key, (lag, row)) in M.items():
    for (Lam, v) in zip(LAMS, row):
        if abs(v) > 1e-12:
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
betas = np.arange(0.4, 2.61, 0.2)
scs = [collapse_scatter(b) for b in betas]
for (b, s) in zip(betas, scs):
    print("   beta %.1f : scatter %.4f" % (b, s))
bstar = float(betas[int(np.argmin(scs))])
betas2 = np.arange(bstar-0.18, bstar+0.181, 0.06)
scs2 = [collapse_scatter(b) for b in betas2]
bstar = float(betas2[int(np.argmin(scs2))])
print("   => beta* = %.2f  (scatter %.4f)" % (bstar, min(scs2)))
xs = np.array([np.log(L**bstar*lag) for (lag, L, v) in pts])
ys = np.array([np.log(v) for (lag, L, v) in pts])
hi = xs > np.median(xs)
tail = np.polyfit(xs[hi], ys[hi], 1)
print("   master tail exponent (large-x half): %.3f   [P2: ~ -2]" % tail[0])

# ---------------- PART D: S-uniformity ----------------------------------------
print("\nPART D — S-uniformity: the {2,3,5} commas vs the {2,3} master")
pts5 = []
for (name, (a, b, c)) in COMMAS235:
    lag = abs(a*LOG2 + b*LOG3 + c*LOG5)
    row = [RES[("235", name, L)] for L in LAMS5]
    print("   %-6s lag %.5f | " % (name, lag) +
          "  ".join("%+9.2e" % v for v in row))
    for (Lam, v) in zip(LAMS5, row):
        if abs(v) > 1e-12:
            pts5.append((lag, Lam, abs(v)))
xs5 = np.array([np.log(L**bstar*lag) for (lag, L, v) in pts5])
ys5 = np.array([np.log(v) for (lag, L, v) in pts5])
devs = []
for (x5, y5) in zip(xs5, ys5):
    sel = np.abs(xs - x5) < 0.8
    if np.sum(sel) >= 2:
        devs.append(y5 - np.median(ys[sel]))
if devs:
    print("   {2,3,5} deviation from the {2,3} master: rms %.3f (log), max %.3f"
          % (float(np.sqrt(np.mean(np.array(devs)**2))),
             float(np.max(np.abs(devs)))))

json.dump({"commas23": {("%d,%d" % k): {"lag": float(M[k][0]),
                                        "M": [float(x) for x in M[k][1]]}
                        for k in M},
           "Lams": [float(L) for L in LAMS],
           "beta_star": float(bstar), "tail": float(tail[0]),
           "scatter": float(min(scs2))},
          open(os.path.join(OUT, "066_comma_ladder.json"), "w"), indent=1)
print("\n[JSON -> _out/066_comma_ladder.json]")
print("""
READING RULES (registered): P1 = collapse with scatter << dynamic range;
P2 = tail ~ -2; P3 = {2,3,5} on the same master. P1+P2+P3 => R_mix is
ONE master function + comma counting + Baker — the density-side
interchange becomes a posable effective theorem; the inch narrows to
the operator-side identification. KILL branches as named.""")
