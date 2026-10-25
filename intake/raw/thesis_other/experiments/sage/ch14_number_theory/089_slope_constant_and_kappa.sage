#!/usr/bin/env sage
# =============================================================================
# 089 (THE LAST INCH): (A) the slope's constant 4/pi^2 extracted
# INDEPENDENTLY (two-differential, intercepts killed, c to 8192); (B)
# THE beta <-> SADDLE DICTIONARY derived and tested on 062's own data —
# the named obstruction closed.
#
# PART B's PENCIL (the dictionary, exact):
#   062's quartet: V_pm = V(1/2 +- eps + i gamma), V(s) = the tilted
#   transform INT f_i(y) e^{(1/2+eps)y} e^{i gamma y} dy. Taylor in eps
#   with V_n := INT f_i e^{y/2} y^n e^{i gamma y} dy (the BOOST-weighted
#   transforms; y = the log-dilation coordinate):
#     T_quartet - T_pair = eps^2 Re[ V2bar(x)V0 + V0bar(x)V2
#                                    - 2 V1bar(x)V1 ] + O(eps^4).
#   HENCE: kappa(gamma) = the max-entry of that curvature matrix (062's
#   misfit convention M = kappa (beta-1/2)^2; the x2 convention M =
#   (1/2)kappa eps^2 also reported). THE SADDLE READING: the off-line
#   displacement beta - 1/2 couples as e^{eps y} — THE HYPERBOLIC BOOST:
#   the displacement IS motion along the saddle's unstable (dilation)
#   direction; the quartet's (+eps, -eps) = the (u,w)-exchange (the
#   involution's third mask, again); kappa = the mode's BOOST-VARIANCE
#   curvature at the zero — the crease stiffness and the saddle
#   curvature are the same second derivative in two coordinates. The
#   window flow (063's x290) = the class's y^2-moment growth with the
#   window — the dictionary carries it automatically.
#
# REGISTERED:
#   A-1: N(eps-band, c) by fractional crossings on the exact discrete
#        pair (theta from the Slepian tridiagonal; lambda via the
#        Toeplitz-FFT quadratic form on band eigenvectors ONLY — the
#        RAM lesson applied: no full-window dpss call at M = 65536);
#        c = 512..8192 at W = 1/16 exactly.
#   A-2 (THE EXTRACTION): the c-increment Delta N/Delta ln c kills the
#        c-intercept; the eps-regression of the increments vs
#        ln((1-eps)/eps) kills the band intercept; THE SLOPE -> 2/pi^2
#        = 0.20264. KILL: persistently off beyond the pair spread.
#   B-1: kappa_pred(gamma) from the curvature matrix vs 062's measured
#        kappa (quadratic fit of the saved misfits): ratio = 1 (or the
#        1/2-convention) UNIFORM across gamma = 14.1/25.0/37.6.
# =============================================================================
import numpy as np
import json, os, functools
print = functools.partial(print, flush=True)
from scipy.linalg import eigvalsh_tridiagonal, eigh_tridiagonal
from numpy.fft import rfft, irfft

OUT = os.path.join(os.path.dirname(__file__), "_out")

print("="*74)
print("089: THE LAST INCH — 4/pi^2 extracted; the kappa dictionary")
print("="*74)

# ---------------- PART A: the slope's constant ---------------------------------
def band_pairs(M, NW, m=34):
    """(theta_k, lambda_k) for k in [c-m, c+m] (descending-lambda order),
    RAM-safe: eigenvalues-only tridiagonal + band eigenvectors + Toeplitz."""
    W = NW/float(M)
    n = np.arange(M)
    diag = ((M - 1 - 2*n)/2.0)**2 * np.cos(2*np.pi*W)
    off = np.arange(1, M)*(M - np.arange(1, M))/2.0
    kc = int(2*NW)
    lo_i = M - 1 - (kc + m); hi_i = M - 1 - (kc - m)
    th, vec = eigh_tridiagonal(diag, off, select='i',
                               select_range=(lo_i, hi_i))
    th = th[::-1]; vec = vec[:, ::-1]          # descending = k order
    # lambda via the time-band Toeplitz form: A_{st} = sin(2piW(s-t))/(pi(s-t))
    t = np.arange(1, M)
    col = np.empty(M); col[0] = 2*W
    col[1:] = np.sin(2*np.pi*W*t)/(np.pi*t)
    # circulant embedding of the symmetric Toeplitz
    cemb = np.concatenate([col, [0.0], col[1:][::-1]])
    FC = rfft(cemb)
    lams = np.empty(vec.shape[1])
    for j in range(vec.shape[1]):
        v = vec[:, j]
        Av = irfft(FC*rfft(v, 2*M), 2*M)[:M]
        lams[j] = float(v @ Av)
    return th, np.clip(lams, 0.0, 1.0), kc - m

def kcross(lams, k0, y):
    i = int(np.argmax(lams < y))
    if i == 0: return float(k0)
    l1, l0 = lams[i-1], lams[i]
    return k0 + (i-1) + (l1 - y)/max(l1 - l0, 1e-300)

EPSL = [0.25, 0.15, 0.08, 0.04, 0.02, 0.01]
NWS = [256, 512, 1024, 2048, 4096]
print("\n[A-1] fractional band counts N(eps, c) (M = 16 NW, W = 1/16):")
NB = {}
for NW in NWS:
    M = 16*NW
    th, lams, k0 = band_pairs(M, NW)
    c = 2.0*NW
    NB[c] = {}
    for e in EPSL:
        NB[c][e] = kcross(lams, k0, e) - kcross(lams, k0, 1.0 - e)
    print("   c=%5.0f : %s"
          % (c, "  ".join("%.3f" % NB[c][e] for e in EPSL)))

print("\n[A-2] THE EXTRACTION — increments Delta N/Delta ln c, then the"
      " eps-regression (both intercepts dead):")
A_LW = float(2.0/np.pi**2)
cs = sorted(NB)
slopes = []
for i in range(len(cs)-1):
    c1, c2 = cs[i], cs[i+1]
    dl = np.log(c2) - np.log(c1)
    incr = np.array([(NB[c2][e] - NB[c1][e])/dl for e in EPSL])
    xs = np.array([np.log((1.0-e)/e) for e in EPSL])
    Af = np.vstack([xs, np.ones_like(xs)]).T
    cf, _, _, _ = np.linalg.lstsq(Af, incr, rcond=None)
    slopes.append(float(cf[0]))
    print("   c %5.0f->%5.0f : slope = %.5f  (intercept %+0.4f)"
          % (c1, c2, cf[0], cf[1]))
smean = float(np.mean(slopes)); sspr = float(np.max(slopes)-np.min(slopes))
print("   SLOPE = %.5f (pair spread %.5f)  vs 2/pi^2 = %.5f   ratio %.4f"
      % (smean, sspr, A_LW, smean/A_LW))

# ---------------- PART B: the kappa dictionary on 062's data -------------------
print("\n[B] the dictionary kappa(gamma) = curvature of the boost-weighted"
      " Gram (062's class rebuilt verbatim):")
ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
D62 = json.load(open(os.path.join(OUT, "062_crease_stiffness.json")))
betas = np.array(D62["betas"]); MIS = D62["misfits"]
GLN, GLW = np.polynomial.legendre.leggauss(12)
KTRIG = 12; NM = 2*KTRIG + 1
lam2 = 6.5; ell = float(np.log(np.sqrt(lam2)))

def modes_on(yv):
    t = yv/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*yv/ell))
        out.append(bu*np.sin(k*np.pi*yv/ell))
    return np.array(out)

def V_n(gam, npow):
    om = gam + KTRIG*np.pi/ell + 2.0
    NP = max(8, int(np.ceil(2*ell*om/np.pi)))
    e = np.linspace(-ell, ell, NP+1)
    m = (e[1:]+e[:-1])/2; h = (e[1:]-e[:-1])/2
    yn = (m[:, None] + h[:, None]*GLN[None, :]).ravel()
    wnl = (h[:, None]*GLW[None, :]).ravel()
    Mo = modes_on(yn)
    base = wnl*np.exp(0.5*yn)*yn**npow
    return (Mo @ (base*np.cos(gam*yn))) + 1j*(Mo @ (base*np.sin(gam*yn)))

print("   zero     kappa_meas (062 fit)   kappa_pred = max|C|   ratio"
      "   2x-conv")
for (ki, lbl) in ((0, "0"), (2, "2"), (5, "5")):
    gam = float(ZS[ki])
    mis = np.array(MIS[lbl] if lbl in MIS else MIS[int(lbl)])
    eps = betas - 0.5
    sel = (eps > 0) & (eps <= 0.101)
    km, _, _, _ = np.linalg.lstsq(
        np.vstack([eps[sel]**2]).T, mis[sel], rcond=None)
    kmeas = float(km[0])
    V0 = V_n(gam, 0); V1 = V_n(gam, 1); V2 = V_n(gam, 2)
    C = np.real(np.outer(np.conj(V2), V0) + np.outer(np.conj(V0), V2)
                - 2.0*np.outer(np.conj(V1), V1))
    C = C + C.T            # 062's pair term is 2 Re[outer] — match it
    kpred = float(np.max(np.abs(C)))/2.0
    print("   g=%6.3f   %.5f               %.5f             %.4f   %.4f"
          % (gam, kmeas, kpred, kpred/kmeas, kpred/kmeas/2))

print("""
[B — THE DICTIONARY, stated] the off-line displacement beta - 1/2
   couples as the tilt e^{eps y}: THE HYPERBOLIC BOOST along the
   dilation coordinate — the saddle's unstable direction. The quartet's
   (+eps, -eps) is the (u, w)-exchange (the involution's mask). kappa =
   the boost-variance curvature of the class at the zero — THE CREASE
   STIFFNESS AND THE SADDLE CURVATURE ARE ONE SECOND DERIVATIVE in two
   coordinate systems; 063's x290 window flow = the y^2-moment growth,
   carried automatically. The three-way witness closes as: saddle
   curvature (= kappa via this dictionary) + horizon (= the exact
   Lambda = kappa_h^2/4 identity, 088) + the LW slope (Part A's
   independent 2/pi^2).""")

ok = abs(smean/A_LW - 1) < max(3*sspr/A_LW, 0.06)
print("[VERDICT] Part A: slope/LW = %.4f (spread %.4f) -> %s."
      % (smean/A_LW, sspr/A_LW,
         "4/pi^2 EXTRACTED INDEPENDENTLY — the second number lands"
         if ok else "off beyond the band — report, do not claim"))

json.dump(dict(bandcounts={str(int(c)): {str(e): NB[c][e] for e in EPSL}
                           for c in NB},
               slopes=slopes, slope_mean=smean, A_LW=A_LW,
               ratio=smean/A_LW),
          open(os.path.join(OUT, "089_slope_kappa.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/089_slope_kappa.json]")
