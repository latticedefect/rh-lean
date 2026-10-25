#!/usr/bin/env sage
# =============================================================================
# 032: WHERE DOES THE PHOTON MARGIN LIVE ON THE ZERO SIDE?
#
# The margin law (receipt 030 + README): mu(lambda) ~ c * sqrt(L) / lambda,
# L = log(lambda); walk form mu ~ c*sqrt(k_max)*(1/sqrt(q))^{k_max},
# k_max = 2L/log q.  Measured, NOT derived.  030's tail-fit shot extracted
# gamma_eff = 1.42 (~sqrt(2)), not gamma_1 = 14.13 -> the mechanism is open.
#
# THIS RECEIPT: decompose the margin over the ACTUAL zeros.  For the starred
# form F = f^* (star) f the engine convention gives F-hat(s) = f-hat(s)*f-hat(1-s),
# so at rho = 1/2 + i*gamma:  F-hat(rho) = |f-hat(1/2+i*gamma)|^2 >= 0, and Weil:
#
#   mu = Q(f,f) = boundary - primes - arch = 2 * SUM_{gamma>0} |f-hat(1/2+i*gamma)|^2
#
# EXACT identity (engine oracle-validated in 026c against 100 zeta zeros).
# Every term is computable -> we can SEE which zeros carry the margin.
#
# THE THREE CANDIDATE MECHANISMS (different mass locations):
#   (1) bump-tail at gamma_1 = 14.13       -> mass pinned at the first zero
#   (2) capacity edge T* = 2*pi*lambda^2   -> mass at the sliding edge
#       (Beurling density: type-L entire functions carry zero-density L/pi;
#        zeta zero density log(T/2pi)/2pi; equal at T* = 2pi e^{2L} = 2pi lam^2
#        = 2pi q^{k_max} -- the WALK-BUDGET reading: the window's flip budget
#        resolves exactly the first N(T*) fringes)
#   (3) family-limited: mass at the 11-mode family's own frequencies ~ k*pi/L
#
# ASSERTS: (a) engine mu reproduces receipt 030 per window;
#          (b) zero-side sum CLOSES the engine mu where the zero table reaches
#              past the mass (lam^2=36: T*=226 < gamma_1200);
#          (c) zero cache integrity (gamma_1 = 14.134725...).
# =============================================================================
import numpy as np
from numpy.linalg import eigh
import json, os

EULER_GAMMA = float(euler_gamma)
XMIN, XMAX, DX = -40.0, 16.8, 0.001          # exact 030 grid (reproducibility)
x = np.arange(XMIN, XMAX + DX/2, DX); NX = len(x)
OUT = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(OUT, exist_ok=True)

# ---------------------------------------------------------------- engine (030)
def mellin_at(g, F, z):
    nz = np.where(np.abs(F) > 1e-13*np.max(np.abs(F)))[0]
    if not len(nz): return 0.0
    sl = slice(max(nz[0]-5,0), min(nz[-1]+5, len(g)))
    return np.trapezoid(F[sl]*np.exp(np.clip(z*g[sl],-700,60)), g[sl])

def W_arch(g, F):
    Fi = lambda xx: np.interp(xx, g, F, left=0.0, right=0.0)
    F1 = float(Fi(0.0)); XC = 0.08
    xs = g[g > XC]
    num = Fi(xs) + np.exp(-xs)*Fi(-xs) - 2.0*np.exp(-xs)*F1
    tail = np.trapezoid(num/(1.0-np.exp(-2.0*xs)), xs)
    gv = lambda xx: ((Fi(xx)+np.exp(-xx)*Fi(-xx)-2.0*np.exp(-xx)*F1)
                     /(1.0-np.exp(-2.0*xx)))
    sliver = XC*(1.5*gv(XC/2)-0.5*gv(XC)+gv(XC))/2
    return (np.log(4*np.pi)+EULER_GAMMA)*F1 + tail + sliver

# prime table to e^16.8 = full grid reach, exactly as receipt 030 (the conv
# carries ~1e-18 FFT dust beyond the true support [-2L,2L]; 030's table
# covered it, so bit-reproduction requires the same table, 024 lesson intact).
UMAX = 16.8
_XPP,_LW = [],[]
for p in prime_range(2, int(np.exp(UMAX))+2):
    lp = float(np.log(p)); m = 1
    while m*lp <= UMAX: _XPP.append(m*lp); _LW.append(lp); m += 1
_XPP = np.array(_XPP); _o = np.argsort(_XPP); _XPP=_XPP[_o]
_LW = np.array(_LW)[_o]
print(f"prime table: {len(_XPP)} prime powers to e^{UMAX}", flush=True)

def primes_F(g, F):
    nz = np.where(np.abs(F) > 1e-18)[0]
    if not len(nz): return 0.0
    k = np.searchsorted(_XPP, float(g[nz[-1]]), side='right')
    if k == 0: return 0.0
    xs = _XPP[:k]
    return float(np.sum(_LW[:k]*(np.interp(xs,g,F,left=0,right=0)
                 + np.exp(-xs)*np.interp(-xs,g,F,left=0,right=0))))

def conv(FA, FB):
    n = int(2**int(np.ceil(np.log2(2*NX))))
    cc = np.fft.irfft(np.fft.rfft(FA,n)*np.fft.rfft(FB,n), n)[:2*NX-1]*DX
    return 2*XMIN + DX*np.arange(2*NX-1), cc

def star(F): return np.exp(-x)*np.interp(-x, x, F, left=0.0, right=0.0)

def bump(t):
    o = np.zeros_like(t); s = np.abs(t) < 1.0
    o[s] = np.exp(1.0-1.0/(1.0-t[s]**2)); return o

# ------------------------------------------------------------ zeta zero cache
N_ZEROS = 1200
CACHE = os.path.join(OUT, "zeros_cache.json")
zs = []
if os.path.exists(CACHE):
    zs = json.load(open(CACHE))
if len(zs) < N_ZEROS:
    from mpmath import mp, zetazero
    mp.dps = 15
    print(f"extending zero cache {len(zs)} -> {N_ZEROS} ...", flush=True)
    for n in range(len(zs)+1, N_ZEROS+1):
        zs.append(float(zetazero(n).imag))
        if n % 100 == 0:
            json.dump(zs, open(CACHE,"w"))
            print(f"  {n} zeros (gamma_{n} = {zs[-1]:.2f})", flush=True)
    json.dump(zs, open(CACHE,"w"))
G_ZEROS = np.array(zs[:N_ZEROS])
assert abs(G_ZEROS[0] - 14.134725) < 1e-5, "zero cache corrupt"
print(f"zeros: {N_ZEROS}, reach gamma = {G_ZEROS[-1]:.1f}", flush=True)

# 030's measured minima (the reproduction targets)
MU_030 = {36: 5.522e-04, 100: 3.450e-04, 400: 1.940e-04, 900: 1.386e-04}

# ------------------------------------------------------------------- the sweep
print("\nzero-side decomposition of the soft mode:", flush=True)
results = []
for lam2 in [36, 100, 400, 900]:
    ell = float(np.log(np.sqrt(float(lam2))))
    fam = [bump(x/ell)]
    for k in range(1, 6):
        fam.append(bump(x/ell)*np.cos(k*np.pi*x/ell))
        fam.append(bump(x/ell)*np.sin(k*np.pi*x/ell))
    n = len(fam); stars = [star(F) for F in fam]
    Q = np.zeros((n,n)); G = np.zeros((n,n))
    for i in range(n):
        for j in range(i, n):
            t, Fc = conv(stars[i], fam[j])
            bnd = np.real(mellin_at(t,Fc,0.0)+mellin_at(t,Fc,1.0))
            Q[i,j]=Q[j,i]= bnd - primes_F(t,Fc) - W_arch(t,Fc)
            G[i,j]=G[j,i]= float(np.trapezoid(fam[i]*fam[j], x))
    Lc = np.linalg.inv(np.linalg.cholesky(G))
    w_all = eigh(Lc @ Q @ Lc.T)
    mu = w_all[0][0]
    a  = Lc.T @ w_all[1][:,0]          # soft-mode coefficients in the raw family

    # ASSERT (a): reproduce receipt 030 (identical pipeline, trimmed prime table)
    assert abs(mu - MU_030[lam2]) < 0.02*abs(MU_030[lam2]) + 2e-7, \
        f"mu mismatch at lam2={lam2}: {mu} vs {MU_030[lam2]}"

    # soft mode on a FINE grid (closed forms, no interpolation)
    dxf = 2.0e-4
    xf = np.arange(-ell, ell + dxf/2, dxf)
    famf = [bump(xf/ell)]
    for k in range(1, 6):
        famf.append(bump(xf/ell)*np.cos(k*np.pi*xf/ell))
        famf.append(bump(xf/ell)*np.sin(k*np.pi*xf/ell))
    f_fine = sum(float(a[i])*famf[i] for i in range(n))
    nrm = float(np.trapezoid(f_fine**2, xf))
    assert abs(nrm - 1.0) < 1e-3, f"soft-mode norm {nrm} != 1"

    # zero-side terms T_k = 2|f-hat(1/2 + i gamma_k)|^2, vectorized in blocks
    u = f_fine*np.exp(0.5*xf)
    w_tr = np.full_like(xf, dxf); w_tr[0] = w_tr[-1] = dxf/2
    uw = u*w_tr
    T = np.zeros(N_ZEROS)
    for b0 in range(0, N_ZEROS, 100):
        gb = G_ZEROS[b0:b0+100]
        ph = np.outer(gb, xf)
        C = np.cos(ph) @ uw; S = np.sin(ph) @ uw
        T[b0:b0+100] = 2.0*(C*C + S*S)
    Zsum = float(np.sum(T))
    cum = np.cumsum(T)
    kpk = int(np.argmax(T))
    centroid = float(np.sum(G_ZEROS*T)/Zsum) if Zsum > 0 else 0.0
    k50 = int(np.searchsorted(cum, 0.5*Zsum))
    k90 = int(np.searchsorted(cum, 0.9*Zsum))
    Tstar = 2*np.pi*lam2
    results.append((lam2, ell, mu, Zsum, G_ZEROS[kpk], centroid,
                    G_ZEROS[min(k50,N_ZEROS-1)], G_ZEROS[min(k90,N_ZEROS-1)], Tstar))
    print(f"  lam^2={lam2:5d} L={ell:.3f}  mu={mu:+.3e}  zero-sum={Zsum:+.3e}"
          f"  ratio={Zsum/mu:6.3f}", flush=True)
    print(f"        mass: peak at gamma={G_ZEROS[kpk]:8.2f}   centroid={centroid:8.2f}"
          f"   50%<{G_ZEROS[min(k50,N_ZEROS-1)]:8.2f}   90%<{G_ZEROS[min(k90,N_ZEROS-1)]:8.2f}", flush=True)
    print(f"        candidates: gamma_1=14.13   T*=2pi*lam^2={Tstar:8.1f}"
          f"   family 5pi/L={5*np.pi/ell:6.2f}", flush=True)

# (b) closure test — OUTCOME: NO CLOSURE (ratio ~ 0.012).  Receipt 032b's
# precision pipeline then proved the ZERO SIDE is the form value (Weil
# identity closes to 3e-13) and the engine's mu is its W_arch small-x
# quadrature error (~5.5e-4, smooth in lambda).  The 028c/030 margin law
# measured the ENGINE FLOOR.  RETRACTED.  The assert now ties this receipt's
# zero side to 032b's precise value instead.
lam2, ell, mu, Zsum = results[0][:4]
print(f"\nzero-side/engine at lam^2=36: {Zsum/mu:.4f}  (NO closure -> see 032b)")
assert abs(Zsum - 6.54074514e-6) < 2e-9, Zsum   # tie to 032b precision audit

# ------------------------------------------------------------------- verdict
print("\nVERDICT TABLE (mechanism = where the mass sits):")
print(f"{'lam^2':>6} {'L':>6} {'peak':>9} {'centroid':>9} {'T*=2pi*l^2':>11} "
      f"{'peak/T*':>8} {'peak/g1':>8}")
for lam2, ell, mu, Zs, gp, gc, g50, g90, Ts in results:
    print(f"{lam2:6d} {ell:6.3f} {gp:9.2f} {gc:9.2f} {Ts:11.1f} "
          f"{gp/Ts:8.4f} {gp/14.134725:8.3f}")
print("""
READING:
  peak fixed at gamma_1 with lambda     -> mechanism (1) bump-tail
  peak tracks T* = 2 pi lambda^2        -> mechanism (2) capacity edge / walk budget
  peak tracks family freq ~ 5 pi / L    -> mechanism (3) family-limited
  ratio < 1 with mass still climbing    -> mass beyond the table (also favors (2))
""")
