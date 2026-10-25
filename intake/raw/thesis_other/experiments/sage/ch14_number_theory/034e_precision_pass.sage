#!/usr/bin/env sage
# =============================================================================
# 034e: THE PRECISION PASS — pin the 034c/034d residual floors and kappa.
#
# Open items from 034c/034d (task #2 of the close-out list):
#  (i)  034c's in-band parameter-free rms = 1.8e-3, Lambda-STABLE 8->32:
#       engine floor or genuine finite-Lambda o(1)? TEST: same pairing at
#       Lam=32 with the pairing panels tightened (base 0.015 -> 0.006,
#       refinement depth 33 -> 40). Floor drops => engine; stays => o(1).
#  (ii) 034d's S={inf,2,3} pairing grade is few-percent and the mixed-
#       orbit atoms (log 3/2, log 6) are the suspected pollution. TEST:
#       push Lam to 64 — the telescope predicts the mixed mass dies
#       further (0.69 -> 0.008 measured 8->32 at log 3/2) and the pairing
#       rms should drop WITH it if the hypothesis is right.
#  (iii) kappa stability across configs (0.0220 at S={inf,2}; sign-flips
#       at S={inf,2,3}) — report per config, no numerology fishing.
# Engine: 034d's collapsed E-weights (rail-verified == 034c at 1.8e-7).
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.special import sici
from scipy.interpolate import CubicSpline

OUT = os.path.join(os.path.dirname(__file__), "_out")
LOG2 = float(np.log(2.0)); LOG3 = float(np.log(3.0))
GLN, GLW = np.polynomial.legendre.leggauss(12)

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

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

def orbit_rungs(a, b, places, W2MAX=40, W3MAX=26, PR=1e-13):
    E2 = Ew(2, a, W2MAX)
    E3 = Ew(3, b, W3MAX) if 3 in places else [(0, 1.0)]
    out = []
    for (w2, e2) in E2:
        for (w3, e3) in E3:
            wt = e2*e3
            if abs(wt) < PR and w2 > 2 and w3 > 2:
                continue
            out.append(((2.0**w2)*(3.0**w3), wt))
    return out

def T_density(u, Lam, places=(2, 3), AMAX=12, BMAX=8):
    eu = np.exp(u); A = Lam*np.exp(-u)
    tot = np.zeros_like(u)
    brange = range(-BMAX, BMAX+1) if 3 in places else [0]
    for a in range(-AMAX, AMAX+1):
        for b in brange:
            if (2.0**(-abs(a)))*(3.0**(-abs(b))) < 1e-9:
                continue
            Q = (2.0**a)*(3.0**b)
            rungs = orbit_rungs(a, b, places)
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

def panels(lo, hi, base, centers, depth=33):
    pts = set([lo, hi])
    for bpt in np.arange(lo, hi+1e-12, base):
        pts.add(float(bpt))
    for c0 in centers:
        for i in range(1, depth+1):
            d = base*(0.5**i)
            for sgn in (+1, -1):
                p = c0 + sgn*d
                if lo < p < hi:
                    pts.add(float(p))
            if d < 1e-10:
                break
    e = np.array(sorted(pts))
    mid = (e[1:]+e[:-1])/2; half = (e[1:]-e[:-1])/2
    keep = half > 1e-13
    un = (mid[keep][:, None] + half[keep][:, None]*GLN[None, :]).ravel()
    wn = (half[keep][:, None]*GLW[None, :]).ravel()
    return un, wn

def probe_pack(ELL, NUS):
    NGr = 8001
    yr = np.linspace(-ELL, ELL, NGr); dyr = yr[1]-yr[0]
    wtr = np.full(NGr, dyr); wtr[0] = wtr[-1] = dyr/2
    Hf = bump(yr/ELL)[None, :]*np.cos(np.outer(NUS, yr))
    NFr = 1 << int(np.ceil(np.log2(2*NGr)))
    ACf = irfft(np.abs(rfft(Hf, NFr))**2, NFr, axis=1)*dyr
    lagr = np.arange(NGr)*dyr
    CSf = [CubicSpline(lagr, ACf[i, :NGr]) for i in range(len(NUS))]
    fh0 = Hf @ wtr
    fh1 = (Hf*np.exp(yr)[None, :]) @ wtr
    MBd = 2.0*fh0*fh1
    F0f = np.array([float(CSf[i](0.0)) for i in range(len(NUS))])
    return CSf, MBd, F0f

def run_config(tag, ELL, places, Zd, Lam, base, depth, NUS, NP4, slope2):
    centers = [0.0, LOG2, -LOG2]
    if 3 in places:
        centers += [LOG3, -LOG3, np.log(1.5), -np.log(1.5),
                    np.log(4/3.0), -np.log(4/3.0)]
    U = max(1.10, 2*ELL + 0.05)
    UN, WN = panels(-U, U, base, centers, depth)
    CSf, MBd, F0f = probe_pack(ELL, NUS)
    auP = np.abs(UN); insP = auP <= 2*ELL - 1e-12
    Xf = np.zeros((len(NUS), len(UN)))
    for i in range(len(NUS)):
        v = np.zeros(len(UN)); v[insP] = CSf[i](auP[insP]); Xf[i] = v
    T = T_density(UN, Lam, places=places)
    paired = Xf @ (WN*T)
    band = (NUS >= 12.0) & (NUS <= 45.0)
    core = MBd - paired/NP4 + slope2*np.log(Lam)*F0f
    kappa = float(np.sum((Zd[band] - core[band])*F0f[band])/np.sum(F0f[band]**2))
    pred = core + kappa*F0f
    rb = pred[band] - Zd[band]
    rs = pred[NUS <= 8.0] - Zd[NUS <= 8.0]
    rms = float(np.sqrt(np.mean(rb**2)))
    sub = float(np.max(np.abs(rs)))
    print("   %-34s | nodes %5d | kappa %+0.5f | in-band rms %.3e | sub-band %.3e"
          % (tag, len(UN), kappa, rms, sub))
    return rms, kappa

print("034e: PRECISION PASS\n")
c034 = json.load(open(os.path.join(OUT, "034c_bicutoff_trace.json")))
NUS = np.array([float(v) for v in c034["nus"]])
Z052 = np.array(c034["Z"])
d034 = json.load(open(os.path.join(OUT, "034d_two_primes.json")))
Z060 = np.array(d034["Z"])

print("(i) 034c floor test — S={inf,2}, ELL=0.52, Lam=32, N'=4, slope/2=2:")
r_def, k_def = run_config("default panels (base .015, d33)", 0.52, (2,),
                          Z052, 32.0, 0.015, 33, NUS, 4, 2.0)
r_tgt, k_tgt = run_config("TIGHT panels  (base .006, d40)", 0.52, (2,),
                          Z052, 32.0, 0.006, 40, NUS, 4, 2.0)
print("   verdict: rms %.3e -> %.3e  (%s)\n"
      % (r_def, r_tgt, "ENGINE floor (drops with tightening)"
         if r_tgt < 0.6*r_def else "Lambda-floor persists (o(1) or model)"))

print("(ii) 034d o(1) test — S={inf,2,3}, ELL=0.60, N'=6, slope/2=1:")
for Lam in [32.0, 64.0]:
    run_config("Lam=%g tight (base .008, d38)" % Lam, 0.60, (2, 3),
               Z060, Lam, 0.008, 38, NUS, 6, 1.0)
# the mixed-orbit masses at Lam=64 (the telescope's continued die-off)
print("\n   mixed-orbit atoms at Lam=64 (vs Lam=32: log3/2 +0.008, log6 +0.058):")
for (name, c0) in [("log(3/2)", np.log(1.5)), ("log 6", LOG2+LOG3),
                   ("log 2", LOG2), ("log 3", LOG3)]:
    ua, wa = panels(c0-0.03, c0+0.03, 0.012, [c0], depth=38)
    Ta = T_density(ua, 64.0)
    hw = 0.005
    m = np.abs(ua - c0) < hw
    mb = (np.abs(ua - c0) >= hw) & (np.abs(ua - c0) < 2*hw)
    mass = float(np.sum(wa[m]*Ta[m]))
    bsl = float(np.sum(wa[m])*np.sum(wa[mb]*Ta[mb])/max(np.sum(wa[mb]), 1e-300))
    print("      %-9s : atom = %+9.5f" % (name, mass - bsl))
print("""
READING: (i) decides whether 034c's 1.8e-3 floor is quadrature (drops with
panel tightening) or a genuine Lambda-stable residual; (ii) tracks the
S={inf,2,3} pairing grade and the mixed-orbit telescope into Lam=64 — if
the rms falls with the mixed atoms, the few-percent grade is the named
finite-Lambda o(1) and the atom convergence chain extends one octave.""")
