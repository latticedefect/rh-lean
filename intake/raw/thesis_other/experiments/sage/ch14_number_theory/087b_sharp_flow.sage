#!/usr/bin/env sage
# =============================================================================
# 087b Part A (Tom's order inside 087b: FACTOR FIRST — done, see header —
# then the E-extension for the ABSOLUTE integer flow): the sharp flow.
#
# PART 0 DISCHARGED (CM 2022 pp. 13-end read; the factor pinned
# ANALYTICALLY from Thm 6.1's proof): the spectrum of 2*Dirac = +-2
# sqrt(alpha), alpha in spec(L) with L = THE HALF-LINE operator on
# [lambda, inf) (ONE outside component, even functions; Prop 5.3's two
# diagonal blocks are spectrally equivalent and feed the +- pair — one
# positive-imaginary eigenvalue PER eigenvalue of L). Their proof line:
# #neg(L, E^2) = 2 sigma(E, lambda) (Prop 4.2), so
#   N_2D(E) = #neg(L, (E/2)^2) = 2 sigma(E/2, sqrt2) = RIEMANN N(E).
# HENCE THE PINNED DICTIONARY: **N_sector(E) = 2 sigma(E, lambda)** and
# at lambda = sqrt2: **N_sector(E) = N_zeros(2E)** — exactly 087's
# empirical A-4, now analytic. No unpinned ratio remains for the
# kappa-witness. [Bonus from the read, recorded: SS7.1 — 2D's classical
# geometry = a 2D BLACK HOLE with horizons at x = +-sqrt2 (2D Einstein,
# Lambda_cosm = 8, no source; their ref: Mann-Shiekh-Tarasov): the band
# edge/counting crease IS a horizon in their own final remark — the
# MP5-throat thread (071/071b) meets CM's geometry head-on. SS7.2: the
# positive spectrum chi(n) = (2n + 1/2)^2 + O(1) — the trivial zeros'
# squares with the metaplectic 1/2-shift (087a's weight, again).]
#
# THIS RECEIPT: the ABSOLUTE flow at the extended range — the actual
# claim 087-first-firing left pending. E to 300 (counts ~340/sector at
# sqrt2), PPW raised to 40 (the FD-error-vs-spacing arithmetic: rel
# err (kh)^2/12 ~ 2.1e-3 of |xi| = 9e4 -> ~190 < spacing ~410), h/X
# laddered. REGISTERED:
#   S-1: the dictionary ratio N_sector(E)/N_zeros(2E) -> 1 with the
#        deviation INSIDE the ladder band across E in [50, 300]; the
#        per-sector/2sigma ratio -> 1 from below (the o(1)).
#   S-2 (THE ABSOLUTE FLOW): the increment ratio
#        [N_s(E_{i+1}) - N_s(E_i)] / [2sigma(E_{i+1}) - 2sigma(E_i)]
#        (the flow per predicted unit — increments kill the additive
#        o(1) constants the way 087's differential killed the common
#        mode) -> 1; KILL: a persistent non-unit increment ratio at
#        the laddered grade = the continuous non-canonical residue.
#   S-3: the lambda-differential rail extended (0.997 at E=100 in
#        087): tracked to E = 300.
# =============================================================================
import numpy as np
import json, os, functools
print = functools.partial(print, flush=True)
from scipy.linalg import eigvalsh_tridiagonal

OUT = os.path.join(os.path.dirname(__file__), "_out")

print("="*74)
print("087b Part A: THE SHARP FLOW — E to 300, factor pinned")
print("="*74)

EMAX = 300.0
PPW = 40.0

def build_mesh(lam, X, ppw, ximax):
    pts = [float(lam)]
    x = float(lam)
    while x < X:
        x2 = x*x
        k2 = ((2*np.pi*lam)**2 * max(x2, lam*lam) + ximax)/max(x2 - lam*lam, 1e-12)
        k = np.sqrt(max(k2, (2*np.pi*lam)**2))
        dx = 2*np.pi/(k*ppw)
        dx = min(dx, 0.02)
        x = x + dx
        pts.append(min(x, X))
    return np.array(pts)

def spectrum_neg(lam, X, ppw, parity, ximax):
    xs = build_mesh(lam, X, ppw, ximax)
    xm = 0.5*(xs[1:] + xs[:-1])
    n = len(xs)
    dxm = np.diff(xs)
    w = np.zeros(n)
    w[0] = dxm[0]/2; w[-1] = dxm[-1]/2
    w[1:-1] = 0.5*(dxm[:-1] + dxm[1:])
    kap = (xm*xm - lam*lam)/dxm
    diag = np.zeros(n); off = np.zeros(n-1)
    diag[:-1] += kap; diag[1:] += kap
    off[:] = -kap
    q = (2*np.pi*lam)**2 * xs*xs
    tg = 2*np.pi*lam
    if parity == 'even':
        gX = np.sin(tg*xs[-1])/xs[-1]
        gpX = tg*np.cos(tg*xs[-1])/xs[-1] - np.sin(tg*xs[-1])/xs[-1]**2
    else:
        gX = np.cos(tg*xs[-1])/xs[-1]
        gpX = -tg*np.sin(tg*xs[-1])/xs[-1] - np.cos(tg*xs[-1])/xs[-1]**2
    rob = (xs[-1]-xs[-2]) * gpX/gX if abs(gX) > 1e-3 else 0.0
    Ad = (-diag + q*w)
    Ad[-1] += -kap[-1]*rob
    Ao = -off
    sw = 1.0/np.sqrt(w)
    d = Ad*sw*sw
    e = Ao*sw[:-1]*sw[1:]
    return eigvalsh_tridiagonal(d, e, select='v', select_range=(-ximax, -1e-9))

def pick_X(lam, Xreq, parity):
    tg = 2*np.pi*lam
    X = Xreq
    for _ in range(300):
        gX = np.sin(tg*X)/X if parity == 'even' else np.cos(tg*X)/X
        if abs(gX)*X > 0.45:
            return X
        X += 0.01
    return X

LAMS = {'sqrt2': float(np.sqrt(2.0)), 'one': 1.0}
ES = np.array([50.0, 75.0, 100.0, 140.0, 190.0, 245.0, 300.0])

# THE BOX-TAIL LAW (the first run's degradation DERIVED — the eighth
# instance of instrument-law-before-number): the box at X loses the
# band phase beyond X:
#   dN(E, X) = (1/pi) INT_X^inf [k_{-E^2}(x) - k_0(x)] dx,
#   k_xi = sqrt(((2pi lam x)^2 - xi)/(x^2 - lam^2)),
# ~ E^2/(4 pi^2 lam X) at leading order. CHECK against run 1: the
# predicted X-shift d(dN)/dX * 12 = 9.2 counts at E = 300 — the
# measured X1->X2 shift was exactly 9. The corrected counts must be
# X-FLAT (the new rail R-X).
from scipy.integrate import quad as _quad
def box_tail(E, X, lam):
    def f(x):
        return (np.sqrt(((2*np.pi*lam*x)**2 + E*E)/(x*x - lam*lam))
                - np.sqrt(((2*np.pi*lam*x)**2)/(x*x - lam*lam)))
    v1, _ = _quad(f, X, 12*X, limit=300)
    rem = E*E/(4*np.pi*np.pi*lam*(12*X))
    return (v1)/np.pi + rem/1.0

print("\n[build] (PPW = %g x ladder 1.5; X = 40/52):" % PPW)
SPEC = {}
XPS = {}
for tag, lam in LAMS.items():
    SPEC[tag] = {}; XPS[tag] = {}
    for (hl, ppw) in (('h1', PPW), ('h2', PPW*1.5)):
        for (xl, X) in (('X1', 40.0), ('X2', 52.0)):
            key = "%s_%s" % (hl, xl)
            sec = {}; xps = {}
            for par in ('even', 'odd'):
                Xp = pick_X(lam, X, par)
                ev = spectrum_neg(lam, Xp, ppw, par, EMAX**2*1.05)
                sec[par] = np.sort(-ev); xps[par] = Xp
            SPEC[tag][key] = sec; XPS[tag][key] = xps
            print("   lam=%s %s : #neg e/o = %d/%d"
                  % (tag, key, len(sec['even']), len(sec['odd'])))

def NofE(absxi, E):
    return int(np.searchsorted(absxi, E*E))

def sector(tag, key, E):
    lam = LAMS[tag]
    tot = 0.0
    for par in ('even', 'odd'):
        tot += NofE(SPEC[tag][key][par], E) \
               + box_tail(E, XPS[tag][key][par], lam)
    return 0.5*tot

def twosig(E, lam):
    return 2*((E/(2*np.pi))*(np.log(E/(2*np.pi)) - 1
              + np.log(4) - 2*np.log(lam)) + lam*lam)

# ---------------- S-1: the dictionary at the extended range --------------------
print("\n[S-1] N_sector(E) [ladder min..max] vs 2sigma and vs N_zeros(2E),"
      " lam = sqrt2:")
print("    E   |  N_s (band)      2sig     ratio    Nz(2E)    ratio")
band = {}
for E in ES:
    vals = [sector('sqrt2', k, E) for k in SPEC['sqrt2']]
    lo, hi = min(vals), max(vals)
    mid = 0.5*(lo+hi)
    ts = twosig(E, LAMS['sqrt2'])
    nz = (2*E/(2*np.pi))*(np.log(2*E/(2*np.pi)) - 1)
    band[E] = (lo, hi, mid, ts, nz)
    print("  %5.0f | %6.1f..%6.1f  %8.2f   %.3f   %8.2f   %.3f"
          % (E, lo, hi, ts, mid/ts, nz, mid/nz))

# ---------------- S-2: THE ABSOLUTE FLOW (increment ratios) --------------------
print("\n[S-2] THE ABSOLUTE FLOW — increment ratios"
      " dN_s/d(2sigma) per E-step (additive o(1) killed):")
flows = []
for i in range(len(ES)-1):
    E1, E2 = ES[i], ES[i+1]
    dN = band[E2][2] - band[E1][2]
    dS = band[E2][3] - band[E1][3]
    dNlo = band[E2][0] - band[E1][1]
    dNhi = band[E2][1] - band[E1][0]
    flows.append(dN/dS)
    print("  E %4.0f->%4.0f : flow = %.4f   [ladder %.3f..%.3f]"
          % (E1, E2, dN/dS, dNlo/dS, dNhi/dS))
fmean = float(np.mean(flows[1:]))
fstd = float(np.std(flows[1:]))
print("   mean flow (E >= 75): %.4f +- %.4f   [registered 1; KILL ="
      " persistent non-unit at the laddered grade]" % (fmean, fstd))

# ---------------- S-3: the differential rail extended --------------------------
print("\n[S-3] the lambda-differential rail at the extended range:")
for E in ES:
    v1 = [sector('one', k, E) for k in SPEC['one']]
    v2 = [sector('sqrt2', k, E) for k in SPEC['sqrt2']]
    dmeas = 0.5*(np.mean(v1) - np.mean(v2))
    dpred = (E/(2*np.pi))*np.log(2.0) - 1.0
    print("  E=%5.0f :  %+7.2f  vs  %+7.2f   ratio %.4f"
          % (E, dmeas, dpred, dmeas/dpred))

ok = abs(fmean - 1.0) < max(3*fstd, 0.05)
print("\n[VERDICT] the ABSOLUTE flow at the extended range: %.4f +- %.4f"
      " -> %s" % (fmean, fstd,
                  "INTEGER (= 1) at the laddered increment grade — the"
                  " pending claim LANDS" if ok else
                  "NON-UNIT — the kill fires; report the number"))

json.dump(dict(E_grid=[float(E) for E in ES],
               band={str(int(E)): [float(v) for v in band[E]] for E in band},
               flows=[float(f) for f in flows],
               flow_mean=fmean, flow_std=fstd),
          open(os.path.join(OUT, "087b_sharp_flow.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/087b_sharp_flow.json]")
