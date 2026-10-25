#!/usr/bin/env sage
# =============================================================================
# 042e: THE KEPLER MECHANISM TEST — what sets the 3/2?
#
# 042/042c measured ln(S_soft) = a − c·λ^p with (p, c) = (3/2, 3) for the
# golden audit's pole 2×2 (class-robust; golden-extremal per 044). The
# derivation task's first fork, posed honestly BEFORE this run:
#   (K) the Kepler law: ln S = a − 3 λ^{3/2} (the BPT orbital clock — the
#       geometric mean of the two sector exponents λ and λ²);
#   (S) the two-sector SUM: ln S = a − c₁λ − c₂λ² — mechanistically the
#       PRODUCT of the two sectors' graded smallnesses (ζ zeros start at
#       γ₁ = 14.13 → slow grading ~ e^{−c₁λ}; χ₅ zeros start at 6.65 →
#       fast grading ~ e^{−c₂λ²}, cf. 037a's measured e^{−1.9λ²}).
# On 042's fitted range the two are degenerate to ~3% (two-point algebra:
# c₁ ≈ 2.35, c₂ ≈ 0.90 mimics 3λ^{3/2} at 3%) — same parameter count, so
# the FIT cannot decide. THE DISCRIMINATOR: the soft DIRECTION's zero-side
# mass split M_ζ vs M_χ per window. Model (S) predicts sector migration
# across the sweep (crossover λ* = c₁/c₂ ≈ 2.6, λ² ≈ 7 — mid-range);
# a single-sector law predicts one sector carries the decay throughout.
#
# Machinery = 042's validated per-window build (identity-checked at
# 5e-6·scale against the combined zero Gram), plus: lift the Schur soft
# vector to the full class (x = [w; −H_cc⁻¹H_cp w]), evaluate its zero
# mass per sector, assert M_ζ + M_χ = S_soft (the identity, per window).
# =============================================================================
import numpy as np, json, os
from scipy.linalg import null_space
from scipy.interpolate import CubicSpline
OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma); KTRIG = 12; NM = 2*KTRIG+1
GLN, GLW = np.polynomial.legendre.leggauss(12)
zz  = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
zch = np.array(json.load(open(os.path.join(OUT, "chi5_zeros_cache.json"))))

def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell)); out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)

def chK(p, m):
    if p == 5: return 1.0
    return 2.0 if (kronecker_symbol(p, 5) == 1 or m % 2 == 0) else 0.0

def ppow(X):
    out = []
    for p in prime_range(2, int(X)+1):
        n = p; m = 1
        while n <= X:
            out.append((int(p), m, int(n), float(np.log(p)))); n *= p; m += 1
    return out

def V_coeff_at(gam, ell, a_co):
    """vhat(1/2+i gam) for the direction with raw-mode coefficients a_co."""
    om = gam + KTRIG*np.pi/ell + 2.0
    NP = max(8, int(np.ceil(2*ell*om/np.pi)))
    e = np.linspace(-ell, ell, NP+1); mid = (e[1:]+e[:-1])/2; ha = (e[1:]-e[:-1])/2
    yn = (mid[:, None]+ha[:, None]*GLN[None, :]).ravel()
    wn = (ha[:, None]*GLW[None, :]).ravel()
    M = modes_on(yn, ell); base = wn*np.exp(0.5*yn)
    prof = a_co @ M
    return float(prof @ (base*np.cos(gam*yn))) + 1j*float(prof @ (base*np.sin(gam*yn)))

def V_at(gam, ell):
    om = gam + KTRIG*np.pi/ell + 2.0
    NP = max(8, int(np.ceil(2*ell*om/np.pi)))
    e = np.linspace(-ell, ell, NP+1); mid = (e[1:]+e[:-1])/2; ha = (e[1:]-e[:-1])/2
    yn = (mid[:, None]+ha[:, None]*GLN[None, :]).ravel()
    wn = (ha[:, None]*GLW[None, :]).ravel()
    M = modes_on(yn, ell); base = wn*np.exp(0.5*yn)
    return (M @ (base*np.cos(gam*yn))) + 1j*(M @ (base*np.sin(gam*yn)))

print("042e: THE KEPLER MECHANISM — sector decomposition of the soft 2x2\n")
LAM2 = [2.5, 3.5, 4.5, 6.0, 7.5, 9.5, 12.0, 14.0, 16.0]
rows = []
for lam2 in LAM2:
    ell = float(np.log(np.sqrt(float(lam2)))); NG = 24001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    Mg = modes_on(y, ell)*np.exp(0.5*y)[None, :]
    wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
    G = (Mg*wtr) @ Mg.T; G = (G+G.T)/2
    NF = int(2**np.ceil(np.log2(2*NG))); FT = np.fft.rfft(Mg, NF)
    CORR = np.empty((NM, NM, NG)); upos = np.arange(NG)*dy
    for i in range(NM):
        cc = np.fft.irfft(np.conj(FT[i])[None, :]*FT, NF, axis=1)*dy
        CORR[i] = cc[:, :NG]
    spl = [[CubicSpline(upos, CORR[i, j]) for j in range(NM)] for i in range(NM)]
    MPK = np.zeros((NM, NM))
    for (p, m, n, ln) in ppow(lam2*(1-1e-12)):
        u = np.log(n)
        if u >= 2*ell-1e-14: continue
        lamK = chK(p, m)*ln
        if lamK == 0.0: continue
        Cu = np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
        MPK += lamK*(n**-0.5)*(Cu+Cu.T)
    MA = (np.log(4*np.pi)+EULER_GAMMA)*G - 2*np.arctanh(np.exp(-2*ell))*G
    NPAN = max(40, int(np.ceil(2*ell/0.05)))
    e = np.linspace(0.0, 2*ell, NPAN+1); mid = (e[1:]+e[:-1])/2; ha = (e[1:]-e[:-1])/2
    xn = (mid[:, None]+ha[:, None]*GLN[None, :]).ravel()
    wn = (ha[:, None]*GLW[None, :]).ravel()
    den = 1.0-np.exp(-2*xn); e2 = np.exp(-0.5*xn); e1 = np.exp(-xn)
    for i in range(NM):
        for j in range(i, NM):
            cs = spl[i][j](xn)+spl[j][i](xn)
            v = float(np.sum(wn*(e2*cs-2*e1*G[i, j])/den))
            MA[i, j] += v
            if j > i: MA[j, i] += v
    MA = (MA+MA.T)/2
    fh0 = (Mg*wtr) @ np.exp(-0.5*y); fh1 = (Mg*wtr) @ np.exp(0.5*y)
    AK = np.outer(fh0, fh1)+np.outer(fh1, fh0)+np.log(5.0)*G-MPK-2.0*MA
    scaleA = max(1.0, np.max(np.abs(AK)))
    Agram = np.zeros((NM, NM))
    for zset in (zz, zch):
        quiet = 0
        for k in range(len(zset)):
            Vk = V_at(zset[k], ell); Tk = 2.0*np.real(np.outer(np.conj(Vk), Vk))
            Agram += Tk
            quiet = quiet+1 if np.max(np.abs(Tk)) < 1e-13*scaleA else 0
            if quiet >= 8: break
    dev = np.max(np.abs(AK-Agram)); assert dev < 5e-6*scaleA, (lam2, dev)
    Lc = np.linalg.inv(np.linalg.cholesky(G)); H = Lc @ AK @ Lc.T; H = (H+H.T)/2
    c0 = Lc @ fh0; c1 = Lc @ fh1
    Qp, _ = np.linalg.qr(np.vstack([c0, c1]).T)
    Bc = null_space(np.vstack([c0, c1]))
    Hpp = Qp.T @ H @ Qp; Hpc = Qp.T @ H @ Bc; Hcc = Bc.T @ H @ Bc
    Hcci = np.linalg.pinv((Hcc+Hcc.T)/2, rcond=1e-10)
    S = Hpp - Hpc @ Hcci @ Hpc.T
    evS, vecS = np.linalg.eigh((S+S.T)/2)
    s0 = float(evS[0]); w0 = vecS[:, 0]
    # lift the Schur minimizer to the full class: x = Qp w - Bc Hcc^{-1} Hcp w
    xfull = Qp @ w0 - Bc @ (Hcci @ (Hpc.T @ w0))
    a_co = Lc.T @ xfull                       # raw-mode coefficients
    # sector masses of the direction
    Mz = 0.0; quiet = 0
    for g in zz:
        t = 2.0*abs(V_coeff_at(float(g), ell, a_co))**2
        Mz += t; quiet = quiet+1 if t < 1e-16*max(Mz, 1e-300) else 0
        if quiet >= 8: break
    Mc = 0.0; quiet = 0
    for g in zch:
        t = 2.0*abs(V_coeff_at(float(g), ell, a_co))**2
        Mc += t; quiet = quiet+1 if t < 1e-16*max(Mc, 1e-300) else 0
        if quiet >= 8: break
    tot = Mz + Mc
    rows.append((lam2, s0, Mz, Mc))
    iddev = abs(tot - s0)/max(abs(s0), 1e-300)
    print("  lam2=%5.1f  S_soft=%+.4e | M_zeta=%.4e  M_chi=%.4e  "
          "M_chi/M_zeta=%8.3f  [sum/S dev %.1e]"
          % (lam2, s0, Mz, Mc, Mc/max(Mz, 1e-300), iddev))

ok = [(l, s) for (l, s, _, _) in rows if s > 1e-12]
lam = np.array([np.sqrt(l) for (l, s) in ok])
lnS = np.log(np.array([s for (l, s) in ok]))
print("\nMODEL COMPARISON (same parameter count, head to head):")
X = np.vstack([np.ones_like(lam), -lam**1.5]).T
cK, _, _, _ = np.linalg.lstsq(X, lnS, rcond=None)
sseK = float(np.sum((lnS - X@cK)**2))
print("  (K) ln S = a - c lam^{3/2} : a=%.4f c=%.4f       SSE=%.4f"
      % (cK[0], cK[1], sseK))
X2 = np.vstack([np.ones_like(lam), -lam, -lam**2]).T
cS, _, _, _ = np.linalg.lstsq(X2, lnS, rcond=None)
sseS = float(np.sum((lnS - X2@cS)**2))
print("  (S) ln S = a - c1 lam - c2 lam^2 : a=%.4f c1=%.4f c2=%.4f SSE=%.4f"
      % (cS[0], cS[1], cS[2], sseS))
best = None
for p in np.arange(0.8, 2.21, 0.05):
    Xp = np.vstack([np.ones_like(lam), -lam**p]).T
    cp, _, _, _ = np.linalg.lstsq(Xp, lnS, rcond=None)
    sp = float(np.sum((lnS - Xp@cp)**2))
    if best is None or sp < best[0]: best = (sp, p, cp)
print("  best single-exponent: p=%.2f c=%.4f SSE=%.4f" % (best[1], best[2][1], best[0]))

print("\nSECTOR MIGRATION (the discriminator):")
print("  lam2  | M_chi/M_zeta |  d ln M_zeta/d lam   d ln M_chi/d lam")
for i in range(1, len(rows)):
    l0, s0, mz0, mc0 = rows[i-1]; l1, s1, mz1, mc1 = rows[i]
    dl = np.sqrt(l1)-np.sqrt(l0)
    if min(mz0, mz1, mc0, mc1) <= 0: continue
    print("  %5.1f |   %8.3f   |   %+8.3f            %+8.3f"
          % (l1, mc1/mz1, np.log(mz1/mz0)/dl, np.log(mc1/mc0)/dl))
json.dump({"rows": [[float(a) for a in r] for r in rows],
           "fitK": [float(v) for v in cK] + [sseK],
           "fitS": [float(v) for v in cS] + [sseS]},
          open(os.path.join(OUT, "042e_kepler_mechanism.json"), "w"))
print("""
READING: if M_chi/M_zeta migrates strongly across the sweep with the
sector slopes tracking ~lam and ~lam^2 respectively, model (S) — the
two-sector product — explains the "Kepler" exponent as the degenerate-fit
shadow of c1*lam + c2*lam^2, and the derivation target becomes the TWO
sector grading laws (bump-spectrum tails vs each L-function's first
zero). If instead one sector carries the decay at a stable share with a
clean lam^{3/2} slope, the Kepler/BPT reading survives the discriminator
and the orbital-clock derivation proceeds. Either way the 042 LAW (the
measured nine-decade curve) stands; what's at stake is its MECHANISM.""")
