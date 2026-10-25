#!/usr/bin/env sage
# =============================================================================
# 065b: THE 065 AUDIT — the first run's verdict re-tested with controls.
#
# 065's first-run flaws (caught at Tom's challenge, before any reuse):
#  (F1) delta un-swept (single 0.02 finite difference, no convergence check);
#  (F2) no error-floor measurement and no positive control — and the g-norm
#       amplifies graded-tail components by 1/lambda_i: it is structurally
#       biased toward TF ~ 1 for ANY perturbation carrying floor-level mass
#       on small directions;
#  (F3) BUG: the "normalized" variant rescaled h by the CENTER diagonal —
#       that is not the correlation-matrix flow (the product-rule terms from
#       dD/dr were dropped), so the per-mode-scaling gauge was never
#       quotiented and 065's "fails in BOTH normalizations" is unsupported.
#
# THE CORRECT GAUGE-QUOTIENTED TEST (this receipt): normalize each stencil
# point by ITS OWN diagonal — Ghat(l) = D(l)^{-1/2} G(l) D(l)^{-1/2} (unit
# diagonal = the maximal diagonal gauge). A conformal flow G -> c(l)G gives
# Ghat IDENTICALLY CONSTANT, so umbilicity-up-to-diagonal-gauge reads as:
#   hhat := (1/2) d(Ghat)/dr  ~  0  (correlations FROZEN),
# against the raw flow rate c_raw as the scale. PRE-REGISTERED BRANCHES:
#  (a) ||hhat|| << |c_raw| * ||Ghat||: correlations frozen -> umbilicity
#      SURVIVES in the diagonal gauge; 065's kill REVERSES (the anisotropy
#      was per-mode norm flow, a gauge artifact).
#  (b) ||hhat|| ~ |c_raw| * ||Ghat||: correlations churn at the flow rate ->
#      065's kill STANDS, now audited.
# CONTROLS: (i) delta in {0.01, 0.02, 0.04} — hhat must be delta-stable;
# (ii) the engine floor measured directly (doubled V_tilt panels; NZ+20
# zeros) and quoted against the differenced signal; (iii) SYNTHETIC
# conformal control: G_syn(+-d) = e^{+-2c d} G0 + (measured floor noise) run
# through the same pipeline — the instrument must read it as conformal
# (hhat_syn at the floor, TF(raw) small), else the instrument is blind and
# NO verdict is available either way.
# Misfit contrast retested in the same gauge: Mhat = D0^{-1/2} M D0^{-1/2}
# (center D is correct for a perturbation AT fixed l; the F3 bug only
# affects FLOWS), with the Frobenius overlap angle(hhat, Mhat) recorded.
#
# PART D (Tom's catch — "did you do both at the same time"): DISPLACE AND
# FLOW TOGETHER. The off-line configuration's window flow h_off, and the
# DIFFERENTIAL FLOW Delta_h = h_off - h_true = (1/2) dM/dr — the evolution
# of the minted shear along the window flow. Both flows share the
# family-geometry term (the sliding-zero shear that swamped 065's
# decomposition), so the difference CANCELS it by construction — the
# correct discriminator. REGISTERED: (D1) criticality in the flow:
# Delta_h scales ~ eps^2 (run eps and eps/2, expect ~4x); (D2) Delta_h is
# structurally distinct from eps^2-scaled h_true (pole fraction /
# principal directions) — else the displacement's dynamics is invisible;
# (D3) the misfit growth rate ||Delta_h||/||M|| recorded against 063's
# kappa-flow slope (d ln kappa / dr ~ 3.6 across its sweep).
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
DELTAS = [0.01, 0.02, 0.04]
EPS_Q = 0.05
CSYN = 3.0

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

def V_tilt(gam, eps, ell, npfac=1):
    om = gam + KTRIG*np.pi/ell + 2.0
    NP = max(8, int(np.ceil(npfac*2*ell*om/np.pi)))
    e = np.linspace(-ell, ell, NP+1)
    m = (e[1:]+e[:-1])/2; h = (e[1:]-e[:-1])/2
    yn = (m[:, None] + h[:, None]*GLN[None, :]).ravel()
    wl = (h[:, None]*GLW[None, :]).ravel()
    M = modes_on(yn, ell)
    base = wl*np.exp((0.5+eps)*yn)
    return (M @ (base*np.cos(gam*yn))) + 1j*(M @ (base*np.sin(gam*yn)))

def gram_at(ell, NZ, npfac=1):
    A = np.zeros((NM, NM))
    for k in range(NZ):
        Vk = V_tilt(float(ZS[k]), 0.0, ell, npfac)
        A += 2.0*np.real(np.outer(np.conj(Vk), Vk))
    return A

def arith_at(ell, lam2):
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

def hat(X):
    d = np.sqrt(np.diag(X))
    return X/np.outer(d, d)

def conformal_split(M, Gref, cut):
    lam, U = np.linalg.eigh(Gref)
    keep = lam >= cut*lam[-1]
    lp = lam[keep]; Up = U[:, keep]; k = int(np.sum(keep))
    if k < 3: return np.nan, np.nan, k
    Mp = Up.T @ M @ Up
    c = float(np.sum(np.diag(Mp)/lp)/k)
    T = Mp - c*np.diag(lp)
    invl = 1.0/lp
    gn = lambda X: float(np.sqrt(np.einsum('ij,j,ji,i->', X, invl, X, invl)))
    nT = gn(T); nM = gn(Mp)
    return c, (nT/nM if nM > 0 else np.nan), k

fro = np.linalg.norm
print("="*74)
print("065b: THE 065 AUDIT — correlation-gauge flow, delta sweep, controls")
print("="*74)

results = {}
for lam2 in [6.5, 16.0]:
    ell = float(np.log(np.sqrt(lam2)))
    A_arith, fh0, fh1 = arith_at(ell, lam2)
    sc = max(1.0, np.max(np.abs(A_arith)))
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
    print("\nlam^2 = %4.1f  (ell = %.4f, NZ = %d, rail %.1e)" % (lam2, ell, NZ, dev))

    # --- (ii) THE ENGINE FLOOR, measured two ways ---
    floorP = gram_at(ell, NZ, npfac=2) - A0          # quadrature floor
    floorZ = gram_at(ell, NZ + 20) - A0              # zero-truncation floor
    fP = fro(hat(A0 + floorP) - hat(A0))
    fZ = fro(hat(A0 + floorZ) - hat(A0))
    print("  floor on Ghat: quadrature %.2e | zero-tail %.2e  (Fro)" % (fP, fZ))

    # --- (i) the correlation-gauge flow, delta-swept ---
    Gh0 = hat(A0)
    c_raw_ref = None
    rows = {}
    print("  delta  |  ||hhat||_F  | floor/(2d) |  c_raw(1e-4) | TF(raw,1e-4)")
    for d in DELTAS:
        Gp = gram_at(ell + d, NZ); Gm = gram_at(ell - d, NZ)
        hraw = 0.5*(Gp - Gm)/(2*d)
        hhat = 0.5*(hat(Gp) - hat(Gm))/(2*d)
        cr, tfr, kk = conformal_split(hraw, A0, 1e-4)
        if d == 0.02: c_raw_ref, hhat_ref = cr, hhat
        fl = max(fP, fZ)/(2*d)
        rows["d%.2f" % d] = dict(hhat=fro(hhat), floor=fl, c_raw=cr, TF_raw=tfr)
        print("  %.2f   |   %8.4f   |  %8.4f  |   %+8.4f   |  %.4f"
              % (d, fro(hhat), fl, cr, tfr))
    nGh = fro(Gh0)
    ratio = fro(hhat_ref)/(abs(c_raw_ref)*nGh) if c_raw_ref else np.nan
    print("  shape-churn ratio ||hhat|| / (|c_raw|*||Ghat||) = %.4f   (<<1 = frozen)"
          % ratio)

    # --- (iii) THE SYNTHETIC CONFORMAL CONTROL through the measured floor ---
    d = 0.02
    Gs_p = np.exp(+2*CSYN*d)*A0 + floorP
    Gs_m = np.exp(-2*CSYN*d)*A0 + floorZ
    hs_raw = 0.5*(Gs_p - Gs_m)/(2*d)
    hs_hat = 0.5*(hat(Gs_p) - hat(Gs_m))/(2*d)
    cs, tfs, _ = conformal_split(hs_raw, A0, 1e-4)
    print("  SYNTHETIC (c = %.1f): c_read = %+.4f, TF(raw) = %.4f, ||hhat_syn|| = %.2e"
          % (CSYN, cs, tfs, fro(hs_hat)))
    print("    -> instrument %s" % ("SEES conformality through the floor"
          if (abs(cs - CSYN) < 0.2*CSYN and fro(hs_hat) < 0.1*fro(hhat_ref))
          else "CHECK: control not clean — verdicts limited"))

    # --- the misfit contrast in the same gauge ---
    gam1 = float(ZS[0])
    Vp = V_tilt(gam1, +EPS_Q, ell); Vm = V_tilt(gam1, -EPS_Q, ell)
    Mq = np.real(np.outer(np.conj(Vp), Vm) + np.outer(np.conj(Vm), Vp)) - terms0
    D0r = np.sqrt(np.diag(A0))
    Mhat = Mq/np.outer(D0r, D0r)
    ov = float(np.sum(hhat_ref*Mhat)/(fro(hhat_ref)*fro(Mhat)))
    print("  misfit in gauge: ||Mhat||_F = %.3e; overlap angle cos(hhat, Mhat) = %+.4f"
          % (fro(Mhat), ov))

    # --- PART D: displace AND flow — the differential flow Delta_h = 1/2 dM/dr ---
    d = 0.02
    Qp2, _ = np.linalg.qr(np.stack([fh0, fh1], axis=1))
    polefrac = lambda X: float(np.linalg.norm(Qp2.T @ X @ Qp2)/np.linalg.norm(X))
    print("  PART D (displace+flow): eps | ||Dh||_F | Dh/eps^2 | floor/(2d) | pole(Dh) | cos(Dh, h_true)")
    partD = {}
    for eq in [EPS_Q, EPS_Q/2]:
        Ms = {}
        for sgn in [+1, -1]:
            l2 = ell + sgn*d
            V0 = V_tilt(gam1, 0.0, l2)
            pair = 2.0*np.real(np.outer(np.conj(V0), V0))
            Vp2 = V_tilt(gam1, +eq, l2); Vm2 = V_tilt(gam1, -eq, l2)
            quart = np.real(np.outer(np.conj(Vp2), Vm2) + np.outer(np.conj(Vm2), Vp2))
            Ms[sgn] = quart - pair
        Dh = 0.5*(Ms[+1] - Ms[-1])/(2*d)
        # h_true at the same stencil for the structural comparison
        hraw02 = None
        Gp2 = gram_at(ell + d, NZ); Gm2 = gram_at(ell - d, NZ)
        hraw02 = 0.5*(Gp2 - Gm2)/(2*d)
        cosT = float(np.sum(Dh*hraw02)/(fro(Dh)*fro(hraw02)))
        fl = max(fP, fZ)/(2*d)
        # the static misfit at this eps for the growth rate
        Vpq = V_tilt(gam1, +eq, ell); Vmq = V_tilt(gam1, -eq, ell)
        Mq_eq = np.real(np.outer(np.conj(Vpq), Vmq) + np.outer(np.conj(Vmq), Vpq)) - terms0
        grow = fro(Dh)/fro(Mq_eq) if fro(Mq_eq) > 0 else np.nan
        partD["eps%.3f" % eq] = dict(Dh=fro(Dh), Dh_over_eps2=fro(Dh)/eq**2,
                                     pole=polefrac(Dh), cos_htrue=cosT,
                                     growth_rate=float(grow), M_static=fro(Mq_eq))
        print("    %.3f | %.4e | %9.4f | %.3e | %7.4f | %+7.4f   (||Dh||/||M|| = %.3f)"
              % (eq, fro(Dh), fro(Dh)/eq**2, fl, polefrac(Dh), cosT, grow))
    results[lam2] = dict(NZ=NZ, rail=float(dev), floorP=fP, floorZ=fZ,
                         churn_ratio=float(ratio), c_raw=float(c_raw_ref),
                         syn_c=float(cs), syn_TF=float(tfs),
                         syn_hhat=float(fro(hs_hat)), Mhat=float(fro(Mhat)),
                         overlap=ov, deltas=rows, partD=partD)

print("""
READING (registered branches): branch (a) — ||hhat|| at the floor and
churn ratio << 1 => correlations FROZEN, umbilicity survives in the
diagonal gauge, 065's kill REVERSES; branch (b) — hhat delta-stable,
well above floor, churn ratio O(1) => the kill STANDS, audited. The
synthetic control gates everything: if it fails, NO verdict.""")
json.dump({str(k): v for k, v in results.items()},
          open(os.path.join(OUT, "065b_dictionary_audit.json"), "w"),
          default=float, indent=1)
print("[JSON -> _out/065b_dictionary_audit.json]")
