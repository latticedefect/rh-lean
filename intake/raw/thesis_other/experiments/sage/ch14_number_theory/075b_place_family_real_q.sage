#!/usr/bin/env sage
# =============================================================================
# 075b: THE PLACE FAMILY AT REAL q — the E_q trace density off the
# integers; the Tamagawa flow N(q) measured continuously; the von
# Mangoldt atom at real q; the in-band morph toward the archimedean
# limit. (The compression certificate's family, calibrated.)
#
# THE TWO FAMILIES, kept straight (the standing caution):
#   F1 kernel-ladder (070b/073): the ARCH DISCRETIZED on the q-lattice —
#      the EM theorem MA_q - MA = -(h/4)G + ... lives here.
#   F2 place family (034c/d, THIS receipt): the arch KEPT, a q-place
#      ADDED — S = {inf, q}; the unit-orbit E-weights and the
#      Connes-Thm-4 trace shape live here; the compression certificate
#      (075c+) is an F2 object. The E-collapse formulas (034d) take p
#      as a parameter and never use integrality (073-P5 proved their
#      telescope at real p): the trace density CONTINUES to real q. At
#      real q the density is the FORMAL E-continuation — its meaning is
#      the interpolating family's geometric side (no measure-theoretic
#      claim about a "place at q"; tier stated).
#
# REGISTERED (before the run):
#   P-1 (rail): places=(2,) reproduces the saved 034c paired curve at
#       Lam = 8 (max dev < 5e-3, the 034d Part-0 standard); the E-weight
#       telescope asserted numerically at real q (the 073-P5 instance).
#   P-2 (the Tamagawa flow): the counterterm slope decodes to
#       d beta/d lnLam = 2*N(q) with N(q) = 2(1-1/q)^{-1} CONTINUOUS in
#       q — predicted slopes 8, 12, 24, 44, 84 at q = 2, 1.5, 1.2, 1.1,
#       1.05. The Mertens/Tamagawa divergence of §15, measured as a flow.
#   P-3 (the atom): the mass at u = log q decodes to N(q)*log(q) — the
#       von Mangoldt weight at REAL q (the unit-orbit geometry's output,
#       off the integers).
#   P-4 (the morph, the certificate-relevant face): in-band (nu in
#       [12, 45], ELL = 0.52 probes) the paired curve at q = 2 TRACKS Z
#       (the support trick: the q-atom IS zeta's 2-channel); at real q
#       the atoms are fake (no L-function) and the curve DECOUPLES from
#       Z; as q -> 1 the renormalized curve approaches an ARCH-ONLY
#       shape. Measured columns: shape-err vs Z; rms vs T1-paired after
#       affine; the trend.
#   P-5 (the endpoint question — registered as a QUESTION, branches
#       open): the q -> 1 in-band limit of paired_q/N(q) against the
#       single-arch reference T1: coefficient -> 1 (the q-place's
#       in-band mass vanishes under renormalization) or -> 2 (the
#       q-ladder becomes a SECOND arch place in-band — the two-real-
#       place / golden-field shape, 070-(i)'s operator face). Either
#       branch fixes 075c's golden-venue bookkeeping.
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.special import sici
from scipy.interpolate import CubicSpline

OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(12)
ELL = 0.52

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

def Si(x):
    return sici(x)[0]

print("="*74)
print("075b: THE PLACE FAMILY AT REAL q — E_q trace density off the integers")
print("="*74)

# ----------------- the E-weights at real q (034d collapse, p -> float) -------
def Ew(q, m, prune=1e-13):
    """[(w, E_q(w))] for orbit exponent m; q real > 1. det if m != 0."""
    out = []
    if m != 0:
        om = min(m, 0)
        out.append((-om-1, -float(q)**om))
        w0 = -om
    else:
        out.append((-1, 1.0/(q-1.0)))
        w0 = 0
    w = w0
    while True:
        wt = (1.0-1.0/q)*float(q)**(-w)
        if wt < prune and w > w0+2:
            break
        out.append((w, wt))
        w += 1
        if w - w0 > 20000: break
    return out

# rail: the telescope at real q (the 073-P5 instance, numeric)
for qt in (1.2, 1.05):
    sdet = sum(e for (_, e) in Ew(qt, 3))
    savg = sum(e for (_, e) in Ew(qt, 0))
    assert abs(sdet) < 1e-10, sdet
    assert abs(savg - qt/(qt-1.0)) < 1e-9, savg
print("\n[rail] E-weight telescope at real q: Sum E(det)=0, Sum E(avg)=q/(q-1)"
      " — exact (q = 1.2, 1.05 asserted)")

def T_density_q(u, Lam, q, AMAX=None):
    """S = {inf, q} trace density at real q (one finite slot), un-normalized.
    Orbits Q = q^a; per-orbit rung ladder from Ew; Si-resonance geometry
    exactly as 034d (places=(p,))."""
    eu = np.exp(u); A = Lam*np.exp(-u)
    tot = np.zeros_like(u)
    if AMAX is None:
        AMAX = int(np.ceil(1.30/np.log(q))) + 2
    for a in range(-AMAX, AMAX+1):
        if float(q)**(-abs(a)) < 1e-9:
            continue
        Q = float(q)**a
        rungs = Ew(q, a)
        Ts = np.array([float(q)**w for (w, e) in rungs])
        Ws = np.array([e for (w, e) in rungs])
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

def T1_density(u, Lam):
    eu = np.exp(u)
    K = 2*np.pi*Lam*Lam*np.exp(-u)
    c1 = np.abs(1.0 - eu); c2 = 1.0 + eu
    t1 = np.where(c1 > 1e-14,
                  Si(K*np.where(c1 > 1e-14, c1, 1.0))/np.where(c1 > 1e-14, c1, 1.0), K)
    t2 = Si(K*c2)/c2
    return 2.0*eu*(t1 + t2)/np.pi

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

# ----------------- probes (= 034c conventions, ELL = 0.52) -------------------
c034 = json.load(open(os.path.join(OUT, "034c_bicutoff_trace.json")))
NUS = np.array([float(v) for v in c034["nus"]]); NP_ = len(NUS)
Zd = np.array([float(v) for v in c034["Z"]])
paired_ref8 = np.array([float(v) for v in c034["curves"]["8"]["C_f"]])
NGr = 8001
yr = np.linspace(-ELL, ELL, NGr); dyr = yr[1]-yr[0]
Hf = bump(yr/ELL)[None, :]*np.cos(np.outer(NUS, yr))
NFr = 1 << int(np.ceil(np.log2(2*NGr)))
ACf = irfft(np.abs(rfft(Hf, NFr))**2, NFr, axis=1)*dyr
lagr = np.arange(NGr)*dyr
CSf = [CubicSpline(lagr, ACf[i, :NGr]) for i in range(NP_)]
F0f = np.array([float(CSf[i](0.0)) for i in range(NP_)])
band = (NUS >= 12.0) & (NUS <= 45.0)

def paired_of(T, UN, WN):
    au = np.abs(UN); ins = au <= 2*ELL - 1e-12
    X = np.zeros((NP_, len(UN)))
    for i in range(NP_):
        v = np.zeros(len(UN)); v[ins] = CSf[i](au[ins]); X[i] = v
    return X @ (WN*T)

# ----------------- P-1: the q = 2 rail ---------------------------------------
LOG2 = float(np.log(2.0))
UN2, WN2 = panels(-1.10, 1.10, 0.02, [0.0, LOG2, -LOG2])
T2 = T_density_q(UN2, 8.0, 2.0, AMAX=14)
pr2 = paired_of(T2, UN2, WN2)
dev = float(np.max(np.abs(pr2 - paired_ref8)))
print("[P-1] q = 2 rail: max|paired - 034c saved| = %.3e  (scale %.2f)"
      % (dev, float(np.max(np.abs(paired_ref8)))))
assert dev < 5e-3, dev

# T1 reference pairing (the arch-only shape), same panel discipline
UN1, WN1 = panels(-1.10, 1.10, 0.02, [0.0])
T1p8 = paired_of(T1_density(UN1, 8.0), UN1, WN1)
T1p32 = paired_of(T1_density(UN1, 32.0), UN1, WN1)

# ----------------- the real-q sweep ------------------------------------------
QLIST = [2.0, 1.5, 1.2, 1.1, 1.05]
RES = {}
print("\n[sweep] S = {inf, q} at real q; Lam in {8, 32}; ELL = %.2f probes" % ELL)
print("   q      N(q)pred  slope/2    atom/(N logq)   shapeZ    rmsT1/scl  aT1/N")
for q in QLIST:
    lq = float(np.log(q))
    Nq = 2.0/(1.0 - 1.0/q)
    centers = [0.0] + [sgn*m*lq for m in range(1, int(np.floor(1.08/lq))+1)
                       for sgn in (+1, -1)]
    UN, WN = panels(-1.10, 1.10, 0.02, centers)
    out = {}
    for Lam in (8.0, 32.0):
        T = T_density_q(UN, Lam, q)
        out[Lam] = dict(paired=paired_of(T, UN, WN))
        # the atom at u = log q (vM at real q), 034c's two-window method
        for hw in (min(0.005, 0.3*lq),):
            m = np.abs(UN - lq) < hw
            mb = (np.abs(UN - lq) >= hw) & (np.abs(UN - lq) < 2*hw)
            mass = float(np.sum(WN[m]*T[m]))
            base = float(np.sum(WN[m])*np.sum(WN[mb]*T[mb]) /
                         max(np.sum(WN[mb]), 1e-300))
            out[Lam]["atom"] = mass - base
    # counterterm slope: affine fits at the two Lam against {Z, F0}
    betas = {}
    for Lam in (8.0, 32.0):
        A_ = np.vstack([Zd[band], F0f[band]]).T
        sol, _, _, _ = np.linalg.lstsq(A_, out[Lam]["paired"][band], rcond=None)
        betas[Lam] = (float(sol[0]), float(sol[1]))
        out[Lam]["alphaZ"], out[Lam]["betaZ"] = float(sol[0]), float(sol[1])
        fit = sol[0]*Zd + sol[1]*F0f
        r = out[Lam]["paired"][band] - fit[band]
        out[Lam]["shapeZ"] = float(np.sqrt(np.mean(r**2)) /
                                   max(abs(sol[0])*np.std(Zd[band]), 1e-300))
    slope = (betas[32.0][1] - betas[8.0][1])/(np.log(32.0) - np.log(8.0))
    # the arch-limit fit: paired vs {T1paired, F0} at Lam = 32
    A1 = np.vstack([T1p32[band], F0f[band]]).T
    s1, _, _, _ = np.linalg.lstsq(A1, out[32.0]["paired"][band], rcond=None)
    fit1 = s1[0]*T1p32 + s1[1]*F0f
    r1 = out[32.0]["paired"][band] - fit1[band]
    rmsT1 = float(np.sqrt(np.mean(r1**2))/max(np.std(out[32.0]["paired"][band]), 1e-300))
    aT1overN = float(s1[0]/Nq)
    atomdec = out[32.0]["atom"]/(Nq*lq)
    RES[q] = dict(Nq=Nq, slope=slope, slope_over2=slope/2.0,
                  atom_dec=float(atomdec),
                  shapeZ=out[32.0]["shapeZ"], rmsT1=rmsT1, aT1_over_N=aT1overN,
                  alphaZ=out[32.0]["alphaZ"])
    print("  %5.2f   %7.3f   %7.3f      %7.4f      %7.4f   %7.4f   %7.4f"
          % (q, Nq, slope/2.0, atomdec, out[32.0]["shapeZ"], rmsT1, aT1overN))

print("\n[P-2] slope/2 vs N(q) = 2(1-1/q)^{-1}: pred {4, 6, 12, 22, 42}")
print("[P-3] atom/(N(q) log q) -> 1 = the von Mangoldt weight at REAL q")
print("[P-4] shapeZ: small only at q = 2 (the support trick needs the atom")
print("      to BE zeta's channel); rmsT1 falling with q = the arch-limit morph")
print("[P-5] aT1/N: the in-band arch coefficient per Tamagawa unit — the")
print("      endpoint question's measured branch (1 = one arch, 2 = two-arch")
print("      / golden shape).")

json.dump({str(k): v for k, v in RES.items()},
          open(os.path.join(OUT, "075b_place_family.json"), "w"),
          indent=1, default=float)
print("\n[JSON -> _out/075b_place_family.json]")
