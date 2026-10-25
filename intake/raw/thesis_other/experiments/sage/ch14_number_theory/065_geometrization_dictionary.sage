#!/usr/bin/env sage
# =============================================================================
# 065: THE GEOMETRIZATION DICTIONARY — first test (Tokura 2208.07962 read in
# full 2026-06-12; reading notes in Refs/_inbox/2208.07962v1_READING_NOTES.md).
#
# THE DICTIONARY UNDER TEST: r = log(lambda) is Tokura's potential coordinate;
# the zero-side Gram A_gram(ell) of the fixed 25-mode class is the candidate
# FIBER METRIC g_Sigma; the window flow is the level-set flow of Lemma 7.
# Tokura Lemma 7(b): at equilibrium the level sets are TOTALLY UMBILICAL —
# h_ab = (1/2) d/dr g_ab = (H/(n-1)) g_ab, PURE CONFORMAL (the fiber only
# breathes). Lemma 5: equilibria are shear-free; an off-line quartet mints
# trace-free (shear/Weyl) content (half of 064B, in a NEW decomposition).
#
# REGISTERED PREDICTIONS (before the run):
#  P1 (umbilicity of the equilibrium flow): h := (1/2) dA_gram/dr is
#     dominantly CONFORMAL to A_gram on the spectral plateau — trace-free
#     fraction qualitatively small and cut-stable. KILL BRANCH: O(1)
#     trace-free fraction in BOTH normalizations => the Gram-as-fiber-metric
#     candidate dies (clean negative; names what the dictionary needs).
#  P2 (anti-umbilicity of minted shear): the quartet misfit
#     M(eps) = quartet(gamma_1, eps) - pair(gamma_1) is dominantly
#     TRACE-FREE (conformal share << 1) in the same frame.
#  P3 (THE CONTRAST — the discriminator): TF_frac(M) >> TF_frac(h).
#     Equilibrium breathes; displacement shears. If both decompose alike,
#     the dictionary is invisible on this class (degenerate-evidence guard).
#  P4 (the breathing rate): H(r) = conformal rate of h, recorded across
#     windows vs 063's kappa flow and the canonical clock — READ THE DATA
#     (steady scalar-flat limit predicts H -> 0; finite window = approach).
#
# METHOD NOTES (032/034b2 discipline): zero-side Gram only (no float-engine
# W_arch in the flow); FIXED zero count across each finite-difference
# stencil; plateau-cut sweep {1e-3, 1e-4, 1e-6} reported, not one cut;
# conformal decomposition in BOTH the raw Gram and the diag-normalized
# (correlation) Gram to separate basis-scaling from geometry.
# Class-restricted (KTRIG=12, 25 modes) — stated, as always.
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.interpolate import CubicSpline

OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma)
ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
GLN, GLW = np.polynomial.legendre.leggauss(12)
KTRIG = 12
NM = 2*KTRIG + 1
DELTA = 0.02           # finite-difference step in r = ell = log(lambda)
EPS_Q = 0.05           # quartet displacement beta - 1/2 for Part B
CUTS = [1e-3, 1e-4, 1e-6]

def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell))
        out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)

def ppow(X):
    out = []
    for p in prime_range(2, int(X)+1):
        n = p
        while n <= X:
            out.append((int(n), float(np.log(p)))); n *= p
    return sorted(out)

def V_tilt(gam, eps, ell):
    om = gam + KTRIG*np.pi/ell + 2.0
    NP = max(8, int(np.ceil(2*ell*om/np.pi)))
    e = np.linspace(-ell, ell, NP+1)
    m = (e[1:]+e[:-1])/2; h = (e[1:]-e[:-1])/2
    yn = (m[:, None] + h[:, None]*GLN[None, :]).ravel()
    wl = (h[:, None]*GLW[None, :]).ravel()
    M = modes_on(yn, ell)
    base = wl*np.exp((0.5+eps)*yn)
    return (M @ (base*np.cos(gam*yn))) + 1j*(M @ (base*np.sin(gam*yn)))

def gram_at(ell, NZ):
    """zero-side Gram with a FIXED zero count (stencil discipline)."""
    A = np.zeros((NM, NM))
    for k in range(NZ):
        Vk = V_tilt(float(ZS[k]), 0.0, ell)
        A += 2.0*np.real(np.outer(np.conj(Vk), Vk))
    return A

def arith_at(ell, lam2):
    """boundary - primes - arch on the class (the 062/063 engine), plus the
    pole vectors. Used for the RAIL at the window center only."""
    NG = 16001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    Mg = modes_on(y, ell)*np.exp(0.5*y)[None, :]
    wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
    G = (Mg*wtr) @ Mg.T; G = (G+G.T)/2
    NF = int(2**np.ceil(np.log2(2*NG))); FT = rfft(Mg, NF)
    CORR = np.empty((NM, NM, NG))
    for i in range(NM):
        cci = irfft(np.conj(FT[i])[None, :]*FT, NF, axis=1)*dy
        CORR[i] = cci[:, :NG]
    upos = np.arange(NG)*dy
    spl = [[CubicSpline(upos, CORR[i, j]) for j in range(NM)] for i in range(NM)]
    fh0 = (Mg*wtr) @ np.exp(-0.5*y); fh1 = (Mg*wtr) @ np.exp(+0.5*y)
    MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)
    MP = np.zeros((NM, NM))
    for (n, ln) in ppow(lam2*(1-1e-12)):
        u = np.log(n)
        if u >= 2*ell - 1e-14: continue
        Cu = np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
        MP += ln*(n**-0.5)*(Cu + Cu.T)
    MA = (np.log(4*np.pi)+EULER_GAMMA)*G - 2*np.arctanh(np.exp(-2*ell))*G
    NPAN = max(40, int(np.ceil(2*ell/0.05)))
    e = np.linspace(0.0, 2*ell, NPAN+1)
    m = (e[1:]+e[:-1])/2; h = (e[1:]-e[:-1])/2
    xn = (m[:, None] + h[:, None]*GLN[None, :]).ravel()
    wn = (h[:, None]*GLW[None, :]).ravel()
    den = 1.0 - np.exp(-2*xn); e2 = np.exp(-0.5*xn); e1 = np.exp(-xn)
    for i in range(NM):
        for j in range(i, NM):
            cs = spl[i][j](xn) + spl[j][i](xn)
            v = float(np.sum(wn*(e2*cs - 2*e1*G[i, j])/den))
            MA[i, j] += v
            if j > i: MA[j, i] += v
    MA = (MA+MA.T)/2
    return MB - MP - MA, fh0, fh1

def conformal_split(M, Gref, cut):
    """plateau-frame conformal decomposition of symmetric M against the
    metric Gref: M = c*Gref + TF with tr_g TF = 0; returns
    (c, TF_fraction in the g-norm, plateau dim)."""
    lam, U = np.linalg.eigh(Gref)
    keep = lam >= cut*lam[-1]
    lp = lam[keep]; Up = U[:, keep]; k = int(np.sum(keep))
    if k < 3: return np.nan, np.nan, k
    Mp = Up.T @ M @ Up
    c = float(np.sum(np.diag(Mp)/lp)/k)
    T = Mp - c*np.diag(lp)
    invl = 1.0/lp
    gn = lambda X: float(np.sqrt(np.sum((X*invl[None, :])*(X.T*invl[None, :]).T * 1.0)
                                 )) if False else float(
        np.sqrt(np.einsum('ij,j,ji,i->', X, invl, X, invl)))
    nT = gn(T); nM = gn(Mp)
    return c, (nT/nM if nM > 0 else np.nan), k

print("="*74)
print("065: THE GEOMETRIZATION DICTIONARY — umbilicity of the window flow")
print("="*74)

WINDOWS = [4.5, 6.5, 9.5, 16.0, 25.0]
results = {}
print("\nPART 0+A+B per window (delta = %.3f in r = log lambda; eps_q = %.2f):" % (DELTA, EPS_Q))
for lam2 in WINDOWS:
    ell = float(np.log(np.sqrt(lam2)))
    # --- center build + rail ---
    A_arith, fh0, fh1 = arith_at(ell, lam2)
    sc = max(1.0, np.max(np.abs(A_arith)))
    # adaptive zero count at center (then FROZEN for the stencil)
    A0 = np.zeros((NM, NM)); quiet = 0; NZ = 0; terms0 = None
    for k in range(len(ZS)):
        Vk = V_tilt(float(ZS[k]), 0.0, ell)
        T = 2.0*np.real(np.outer(np.conj(Vk), Vk))
        if k == 0: terms0 = T
        A0 += T; NZ = k+1
        quiet = quiet+1 if np.max(np.abs(T)) < 1e-13*sc else 0
        if quiet >= 8: break
    dev = np.max(np.abs(A_arith - A0))
    assert dev < 3e-6*sc, "rail failed at lam2=%s: %.2e" % (lam2, dev)
    # --- Part A: the flow h = (1/2) dG/dr, frozen NZ ---
    Gm = gram_at(ell-DELTA, NZ); Gp = gram_at(ell+DELTA, NZ)
    hflow = 0.5*(Gp - Gm)/(2*DELTA)
    # --- Part B: the quartet misfit (pure displacement content) ---
    gam1 = float(ZS[0])
    Vp = V_tilt(gam1, +EPS_Q, ell); Vm = V_tilt(gam1, -EPS_Q, ell)
    Mq = np.real(np.outer(np.conj(Vp), Vm) + np.outer(np.conj(Vm), Vp)) - terms0
    # --- pole plane (e^{-y/2}, e^{+y/2} directions in mode space) ---
    Qp, _ = np.linalg.qr(np.stack([fh0, fh1], axis=1))
    pole = lambda X: float(np.linalg.norm(Qp.T @ X @ Qp)/np.linalg.norm(X))
    # --- decompositions: raw and diag-normalized, per cut ---
    Dn = 1.0/np.sqrt(np.diag(A0))
    Ahat = A0*np.outer(Dn, Dn); hhat = hflow*np.outer(Dn, Dn); Mhat = Mq*np.outer(Dn, Dn)
    row = {"ell": ell, "NZ": NZ, "rail": float(dev),
           "pole_h": pole(hflow), "pole_M": pole(Mq),
           "trace_rate": float(np.trace(hflow)/np.trace(A0))}
    print("\n  lam^2 = %4.1f  (ell = %.4f, NZ = %d, rail %.1e)" % (lam2, ell, NZ, dev))
    print("    cut    | k  |  H-rate(raw) TF(h,raw) |  H-rate(nrm) TF(h,nrm) | TF(M,raw) TF(M,nrm)")
    for cut in CUTS:
        cr, tfr, kr = conformal_split(hflow, A0, cut)
        cn, tfn, kn = conformal_split(hhat, Ahat, cut)
        _, tmr, _ = conformal_split(Mq, A0, cut)
        _, tmn, _ = conformal_split(Mhat, Ahat, cut)
        row["cut%.0e" % cut] = dict(k=kr, H_raw=cr, TFh_raw=tfr, k_n=kn,
                                    H_nrm=cn, TFh_nrm=tfn, TFM_raw=tmr, TFM_nrm=tmn)
        print("    %.0e | %2d |   %+9.4f   %7.4f  |   %+9.4f   %7.4f  |  %7.4f   %7.4f"
              % (cut, kr, cr, tfr, cn, tfn, tmr, tmn))
    print("    pole-plane fraction: flow h = %.4f | misfit M = %.4f  (064B: M off-pole)"
          % (row["pole_h"], row["pole_M"]))
    results[lam2] = row

print("\n" + "="*74)
print("PART C: the breathing rate H(r) across the flow (read the data)")
print("="*74)
print("  lam^2 |   d ln(tr G)/dr  |  H-rate(nrm, cut 1e-4)")
for lam2 in WINDOWS:
    r = results[lam2]
    print("  %5.1f |     %+8.4f     |     %+8.4f"
          % (lam2, 2*r["trace_rate"], r["cut1e-04"]["H_nrm"]))

print("""
READING RULES (registered in the header):
 P1 passes iff TF(h) is small/cut-stable in at least the normalized Gram;
 P2 passes iff TF(M) ~ O(1); P3 = the contrast TF(M) >> TF(h);
 P4 = the H(r) trend, recorded vs 063's kappa flow. Kill branches as named.""")
json.dump({str(k): v for k, v in results.items()},
          open(os.path.join(OUT, "065_geometrization_dictionary.json"), "w"),
          default=float, indent=1)
print("[JSON -> _out/065_geometrization_dictionary.json]")
