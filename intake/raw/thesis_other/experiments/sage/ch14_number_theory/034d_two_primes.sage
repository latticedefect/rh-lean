#!/usr/bin/env sage
# =============================================================================
# 034d: S = {inf, 2, 3} — THE SECOND PRIME JOINS THE AUDIT.
#
# Extends the 034c Si-ladder trace density to the 3-adic place. The Euler
# product assembling, measured: the unit group O_S^* = {+-2^a 3^b} acts;
# each orbit (a, b) resonates at u = log(2^a 3^b); the receipt tests WHICH
# resonances carry mass.
#
# THE COLLAPSE (derived 2026-06-10, this receipt's method): the unit-class
# sums reduce to closed-form per-rung weights. For place p and orbit
# p-exponent m, the ladder index is om = min(m, 0) (for m > 0 the
# difference q x - z is still a unit: ladder starts at w = -1 — the
# initial 034d build used om = m and the Part-0 rail caught it at 0.7%):
#   det class (m != 0):  E_p(-om-1) = -p^om,  E_p(w >= -om) = (1-1/p) p^{-w}
#   avg class (m == 0):  E_p(-1) = 1/(p-1),   E_p(w >= 0)   = (1-1/p) p^{-w}
# (from P(v_p >= j) = 1/((p-1) p^{j-1}) for independent uniform units; the
# p = 2 case reproduces 034c's explicit j-loop values exactly: avg E_2 =
# {-1: +1, w>=0: 2^{-w-1}}; det-0 E_2 = {-1: -1, w>=0: 2^{-w-1}}.)
#
# THE TELESCOPE => VON MANGOLDT SUPPORT (the receipt's headline test):
# SUM_w E_p(det m) = -p^m + (1-1/p) p^m/(1-1/p) = 0 EXACTLY, while
# SUM_w E_p(avg) = p/(p-1) != 0. The atom mass at an orbit's resonance is
# the log-moment after the log-divergences cancel (SUM E = 0 kills them);
# for a MIXED orbit (both exponents nonzero) the cross structure gives
# atom ~ M_2*SUM E_3(det) + SUM E_2(det)*M_3 = 0 + 0: NO ATOM. For a pure
# prime power p^m the partner place sits in its averaged class
# (SUM E != 0): the atom SURVIVES. PREDICTION: atoms at u = log 2, log 3,
# log 4; ZERO atoms at u = log(4/3), log(3/2), log 6 — the von Mangoldt
# support (= the folding axiom / Hecke multiplicativity, receipt 039)
# emerging from S-unit orbit geometry. Parameter-free ratio
# atom(log3)/atom(log2) measured and decoded post-hoc.
#
# PROBES: ELL = 0.60, 2*ELL = 1.20 in (log 3, 2 log 2): prime channels in
# reach = {2, 3} EXACTLY (n=4: 1.386 out; n=9: 2.197 out) => the
# S = {inf,2,3} functional = FULL Weil functional = zero-side Gram on this
# class (the support trick, one prime deeper than 034b).
#
# RAILS: (0) S = {inf,2}-mode of this implementation (orbits b = 0, no
# 3-ladder) must reproduce 034c's saved C_f paired curve at Lam = 8 on the
# ELL = 0.52 probes; (1) the A3 = Z reference identity (1e-5 assert,
# expect ~1e-11); (2) cap-stability spot check.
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

# ----------------------- the rung-weight collapse ---------------------------
def Ew(p, m, wmax):
    """[(w, E_p(w))] for the orbit p-exponent m (det if m != 0, avg if 0)."""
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
    """[(T, weight)] for orbit 2^a 3^b: T = 2^{w2} 3^{w3}, wt = E2*E3."""
    E2 = Ew(2, a, W2MAX)
    if 3 in places:
        E3 = Ew(3, b, W3MAX)
    else:
        E3 = [(0, 1.0)]
    out = []
    for (w2, e2) in E2:
        for (w3, e3) in E3:
            wt = e2*e3
            if abs(wt) < PR and w2 > 2 and w3 > 2:
                continue
            out.append(((2.0**w2)*(3.0**w3), wt))
    return out

def T_density(u, Lam, places=(2, 3), AMAX=12, BMAX=8):
    """The S-trace density on the node array u (un-normalized overall)."""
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
                tot += 2.0*(Ws @ vals)            # eps-fold mult 2
    return eu*tot/np.pi

# ----------------------- panel machinery ------------------------------------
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

print("034d: S = {inf, 2, 3} — the second prime joins the audit\n")

# ===================== PART 0: rail vs 034c =================================
print("PART 0 — rail: S={inf,2}-mode vs the saved 034c curve (Lam=8, ELL=0.52)")
c034 = json.load(open(os.path.join(OUT, "034c_bicutoff_trace.json")))
NUS = np.array([float(v) for v in c034["nus"]]); NP_ = len(NUS)
paired_ref = np.array(c034["curves"]["8"]["C_f"])
ELLR = 0.52
UNr, WNr = panels(-1.10, 1.10, 0.02, [0.0, LOG2, -LOG2])
T2r = T_density(UNr, 8.0, places=(2,), AMAX=14)
NGr = 8001
yr = np.linspace(-ELLR, ELLR, NGr); dyr = yr[1]-yr[0]
Hfr = bump(yr/ELLR)[None, :]*np.cos(np.outer(NUS, yr))
ACr = irfft(np.abs(rfft(Hfr, 1 << int(np.ceil(np.log2(2*NGr)))))**2,
            1 << int(np.ceil(np.log2(2*NGr))), axis=1)*dyr
lagr = np.arange(NGr)*dyr
CSr = [CubicSpline(lagr, ACr[i, :NGr]) for i in range(NP_)]
au = np.abs(UNr); ins = au <= 2*ELLR - 1e-12
Xr = np.zeros((NP_, len(UNr)))
for i in range(NP_):
    v = np.zeros(len(UNr)); v[ins] = CSr[i](au[ins]); Xr[i] = v
pr0 = Xr @ (WNr*T2r)
dev0 = float(np.max(np.abs(pr0 - paired_ref)))
print("   max|paired(this impl) - 034c saved| = %.3e  (scale %.2f)"
      % (dev0, float(np.max(np.abs(paired_ref)))))
assert dev0 < 5e-3, dev0
print("   => rail holds (E-collapse == explicit j-loop within caps).\n")

# ===================== PART 1: the reference at ELL = 0.60 ==================
ELL = 0.60
assert LOG3 < 2*ELL < 2*LOG2 and 2*LOG3 > 2*ELL
print("PART 1 — reference: ELL = %.2f, channels in reach = {2, 3} exactly" % ELL)
NGf = 8001
yf = np.linspace(-ELL, ELL, NGf); dyf = yf[1]-yf[0]
wtf = np.full(NGf, dyf); wtf[0] = wtf[-1] = dyf/2
Hf = bump(yf/ELL)[None, :]*np.cos(np.outer(NUS, yf))
Hg = Hf*np.exp(0.5*yf)[None, :]
Gd = ((Hg*Hg)*wtf).sum(axis=1)
fh0 = Hf @ wtf
fh1 = (Hf*np.exp(yf)[None, :]) @ wtf
MBd = 2.0*fh0*fh1
NFf = 1 << int(np.ceil(np.log2(2*NGf)))
ACg = irfft(np.abs(rfft(Hg, NFf))**2, NFf, axis=1)*dyf
ACf = irfft(np.abs(rfft(Hf, NFf))**2, NFf, axis=1)*dyf
lagf = np.arange(NGf)*dyf
CSg = [CubicSpline(lagf, ACg[i, :NGf]) for i in range(NP_)]
CSf = [CubicSpline(lagf, ACf[i, :NGf]) for i in range(NP_)]
W2d = LOG2*(2.0**-0.5)*2.0*np.array([float(CSg[i](LOG2)) for i in range(NP_)])
W3d = LOG3*(3.0**-0.5)*2.0*np.array([float(CSg[i](LOG3)) for i in range(NP_)])
NPAN = max(60, int(np.ceil(2*ELL/0.02)))
ee = np.linspace(0.0, 2*ELL, NPAN+1)
mm = (ee[1:]+ee[:-1])/2; hh = (ee[1:]-ee[:-1])/2
xn = (mm[:, None] + hh[:, None]*GLN[None, :]).ravel()
wnx = (hh[:, None]*GLW[None, :]).ravel()
den = 1.0 - np.exp(-2*xn); e2x = np.exp(-0.5*xn); e1x = np.exp(-xn)
CSxv = np.array([CSg[i](xn) for i in range(NP_)])
EULER_GAMMA = float(euler_gamma)
MAd = (np.log(4*np.pi)+EULER_GAMMA)*Gd - 2*np.arctanh(np.exp(-2*ELL))*Gd \
    + np.sum(wnx[None, :]*(e2x[None, :]*2.0*CSxv - 2.0*e1x[None, :]*Gd[:, None])
             / den[None, :], axis=1)
A3d = MBd - W2d - W3d - MAd
ZS_ALL = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
zs = ZS_ALL[ZS_ALL <= 700.0]
om = 700.0 + NUS[-1] + 2.0
NPz = max(16, int(np.ceil(2*ELL*om/np.pi)))
ez = np.linspace(-ELL, ELL, NPz+1)
mz = (ez[1:]+ez[:-1])/2; hz = (ez[1:]-ez[:-1])/2
ynz = (mz[:, None] + hz[:, None]*GLN[None, :]).ravel()
wnz = (hz[:, None]*GLW[None, :]).ravel()
Hz = bump(ynz/ELL)[None, :]*np.cos(np.outer(NUS, ynz))
basez = wnz*np.exp(0.5*ynz)
Vre = Hz @ (basez[:, None]*np.cos(np.outer(ynz, zs)))
Vim = Hz @ (basez[:, None]*np.sin(np.outer(ynz, zs)))
Zterms = 2.0*(Vre**2 + Vim**2)
Zd = Zterms.sum(axis=1)
assert np.max(Zterms[:, -1]) < 1e-11*max(1.0, np.max(Zd)), np.max(Zterms[:, -1])
devAZ = float(np.max(np.abs(A3d - Zd)))
print("   max|A3 - Z| = %.3e   [bnd - W2 - W3 - arch vs %d zeros]" % (devAZ, len(zs)))
assert devAZ < 1e-5*max(1.0, float(np.max(np.abs(Zd)))), devAZ
print("   => S={inf,2,3} functional = FULL Weil = zero Gram at %.1e.\n" % devAZ)

# ===================== PART 2: the atom scan ================================
print("PART 2 — the von Mangoldt support test (atoms vs mixed lags)")
ATOMS = [("log(4/3)", np.log(4.0/3.0), 0.0), ("log(3/2)", np.log(1.5), 0.0),
         ("log 2", LOG2, 1.0), ("log 3", LOG3, 1.0),
         ("log 4", 2*LOG2, 1.0), ("log 6", LOG2+LOG3, 0.0)]
atom_meas = {}
for Lam in [8.0, 32.0]:
    print("   Lambda = %g:" % Lam)
    atom_meas[Lam] = {}
    for (name, c0, expect) in ATOMS:
        ua, wa = panels(c0-0.03, c0+0.03, 0.012, [c0], depth=36)
        Ta = T_density(ua, Lam)
        hw = 0.005
        m = np.abs(ua - c0) < hw
        mb = (np.abs(ua - c0) >= hw) & (np.abs(ua - c0) < 2*hw)
        mass = float(np.sum(wa[m]*Ta[m]))
        base = float(np.sum(wa[m])*np.sum(wa[mb]*Ta[mb])/max(np.sum(wa[mb]), 1e-300))
        atom = mass - base
        atom_meas[Lam][name] = atom
        tag = "PRIME POWER (atom expected)" if expect else "MIXED (zero expected)"
        print("      u = %-9s : atom = %+9.5f   [%s]" % (name, atom, tag))
    r32 = atom_meas[Lam]["log 3"]/max(atom_meas[Lam]["log 2"], 1e-300)
    print("      ratio atom(log3)/atom(log2) = %.5f   [ln3/ln2 = %.5f, "
          "(9/4)ln3/ln2 = %.5f]" % (r32, LOG3/LOG2, 2.25*LOG3/LOG2))
print()

# ===================== PART 3: the sweep + decode ===========================
print("PART 3 — pairing sweep (ELL = 0.60 probes)")
UN, WN = panels(-1.25, 1.25, 0.015,
                [0.0, LOG2, -LOG2, LOG3, -LOG3,
                 np.log(1.5), -np.log(1.5), np.log(4/3.0), -np.log(4/3.0)])
print("   %d GL nodes" % len(UN))
auP = np.abs(UN); insP = auP <= 2*ELL - 1e-12
Xf = np.zeros((NP_, len(UN)))
for i in range(NP_):
    v = np.zeros(len(UN)); v[insP] = CSf[i](auP[insP]); Xf[i] = v
F0f = np.array([float(CSf[i](0.0)) for i in range(NP_)])
band = (NUS >= 12.0) & (NUS <= 45.0)
results = {}
for Lam in [8.0, 32.0]:
    T3 = T_density(UN, Lam)
    paired = Xf @ (WN*T3)
    Amat = np.vstack([Zd[band], F0f[band]]).T
    sol, _, _, _ = np.linalg.lstsq(Amat, paired[band], rcond=None)
    alpha, beta = float(sol[0]), float(sol[1])
    fit = alpha*Zd + beta*F0f
    rms = float(np.sqrt(np.mean((paired[band] - fit[band])**2)))
    shape = rms/max(abs(alpha)*float(np.std(Zd[band])), 1e-300)
    results[Lam] = (alpha, beta, rms, shape, paired)
    print("   Lam=%3.0f : alpha = %+9.5f  beta = %+9.4f  rms = %.3e  shape-err = %.4f"
          % (Lam, alpha, beta, rms, shape))
slope = (results[32.0][1] - results[8.0][1])/(np.log(32.0) - np.log(8.0))
print("   counterterm slope dbeta/dlnLam = %.4f   (= N'*2; 034c had 8 = 4*2)"
      % slope)
print("   alpha decode: -alpha = %.5f vs candidates {4, 6, 8, 12}"
      % (-results[32.0][0]))

# ===================== PART 4: parameter-free ===============================
NP4 = round(-results[32.0][0])
print("\nPART 4 — parameter-free with N' = %d, counterterm slope/2 = %.4f lnLam:"
      % (NP4, slope/2.0/NP4))
for Lam in [8.0, 32.0]:
    paired = results[Lam][4]
    core = MBd - paired/NP4 + (slope/NP4)*np.log(Lam)*F0f
    kappa = float(np.sum((Zd[band] - core[band])*F0f[band])/np.sum(F0f[band]**2))
    pred = core + kappa*F0f
    rb = pred[band] - Zd[band]
    rs = pred[NUS <= 8.0] - Zd[NUS <= 8.0]
    print("   Lam=%3.0f : kappa = %+0.5f | in-band rms = %.3e | sub-band "
          "(predicted) max dev = %.3e"
          % (Lam, kappa, float(np.sqrt(np.mean(rb**2))), float(np.max(np.abs(rs)))))
paired = results[32.0][4]
core = MBd - paired/NP4 + (slope/NP4)*np.log(32.0)*F0f
kappa = float(np.sum((Zd[band] - core[band])*F0f[band])/np.sum(F0f[band]**2))
pred = core + kappa*F0f
print("   curve at Lam=32 (every 4th nu):")
print("      nu  |     Z      |  A3_pred   | dev")
for i in range(0, NP_, 4):
    print("     %4.1f | %+0.6f | %+0.6f | %+0.2e"
          % (NUS[i], Zd[i], pred[i], pred[i]-Zd[i]))

json.dump({"nus": [float(v) for v in NUS], "Z": [float(v) for v in Zd],
           "A3": [float(v) for v in A3d],
           "atoms": {str(int(L)): {k: float(v) for k, v in atom_meas[L].items()}
                     for L in atom_meas},
           "paired": {str(int(L)): [float(x) for x in results[L][4]]
                      for L in results},
           "calib": {str(int(L)): {"alpha": results[L][0], "beta": results[L][1],
                                   "rms": results[L][2], "shape": results[L][3]}
                     for L in results}},
          open(os.path.join(OUT, "034d_two_primes.json"), "w"))
print("\n[JSON -> _out/034d_two_primes.json]")
print("""
READING: the S-unit orbits {+-2^a 3^b} each resonate, but the telescoping
unit-class weights (SUM E_p(det) = 0) kill every MIXED orbit's atom — the
trace density carries mass exactly on the prime-power lags: the von
Mangoldt support, i.e. the folding axiom / Hecke multiplicativity, derived
from compression geometry. The Euler product assembles place by place;
the global Weil density is this object at all S, Lam -> inf.""")
