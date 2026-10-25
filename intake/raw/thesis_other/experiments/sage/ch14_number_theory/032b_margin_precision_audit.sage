#!/usr/bin/env sage
# =============================================================================
# 032b: PRECISION AUDIT of the windowed photon margin.
#
# Receipt 032 found: the zero-side sum 2*SUM|f-hat(1/2+i gamma)|^2 for the
# engine's soft mode is only 1-2% of the engine's mu (6.5e-6 vs 5.5e-4 at
# lam^2=36), with the captured mass sitting AT gamma_1 = 14.13.  Either the
# zero side has a bug, or THE ENGINE'S MARGIN IS ITS OWN ERROR FLOOR (026c
# battery validated 8e-5 ABSOLUTE; every measured margin is within ~7x that).
#
# THIS RECEIPT decides, with a from-scratch mpmath pipeline (dps=25, no FFT,
# no 1e-3-grid interpolation, no arch sliver).  Structure of the starred form
# F = f^* (star) f makes precision evaluation easy:
#     F-hat(z) = f-hat(z) f-hat(1-z)        -> boundary = 2 f-hat(0) f-hat(1)
#     F(u)     = INT f(y) f(y+u) e^y dy     -> F(-u) = e^u F(u)   (algebra)
#     prime side = SUM Lam(n)[F(log n)+e^{-log n}F(-log n)] = 2 SUM Lam(n) F(log n)
#     arch = (log 4pi + gamma)F(0) + INT_0^inf [2F(x)-2e^{-x}F(0)]/(1-e^{-2x}) dx
#     zero side = 2 SUM_{gamma>0} |f-hat(1/2+i gamma)|^2     (Weil, exact)
#
# VERDICT LOGIC:
#   Q_precise == zero side  (to ~1e-10)  AND  Q_precise << Q_engine
#       -> the 028c/030 margin law measured the ENGINE, not the form. RETRACT.
#   Q_precise == Q_engine  -> the 032 zero side is buggy; find the bug.
# Also prints the per-term breakdown (boundary/primes/arch) engine vs precise,
# localizing any engine bias.
# =============================================================================
import numpy as np
from numpy.linalg import eigh
import json, os
from mpmath import mp, mpf, exp as mexp, log as mlog, sqrt as msqrt, \
     quad as mquad, euler as meuler, pi as mpi, cos as mcos, sin as msin

EULER_GAMMA = float(euler_gamma)
XMIN, XMAX, DX = -40.0, 16.8, 0.001
x = np.arange(XMIN, XMAX + DX/2, DX); NX = len(x)
OUT = os.path.join(os.path.dirname(__file__), "_out")

# ----------------------------------------------------- engine (exactly as 030)
def mellin_at(g, F, z):
    nz = np.where(np.abs(F) > 1e-13*np.max(np.abs(F)))[0]
    if not len(nz): return 0.0
    sl = slice(max(nz[0]-5,0), min(nz[-1]+5, len(g)))
    return np.trapezoid(F[sl]*np.exp(np.clip(z*g[sl],-700,60)), g[sl])

def W_arch_eng(g, F):
    Fi = lambda xx: np.interp(xx, g, F, left=0.0, right=0.0)
    F1 = float(Fi(0.0)); XC = 0.08
    xs = g[g > XC]
    num = Fi(xs) + np.exp(-xs)*Fi(-xs) - 2.0*np.exp(-xs)*F1
    tail = np.trapezoid(num/(1.0-np.exp(-2.0*xs)), xs)
    gv = lambda xx: ((Fi(xx)+np.exp(-xx)*Fi(-xx)-2.0*np.exp(-xx)*F1)
                     /(1.0-np.exp(-2.0*xx)))
    sliver = XC*(1.5*gv(XC/2)-0.5*gv(XC)+gv(XC))/2
    return (np.log(4*np.pi)+EULER_GAMMA)*F1 + tail + sliver

UMAX = 16.8
_XPP,_LW = [],[]
for p in prime_range(2, int(np.exp(UMAX))+2):
    lp = float(np.log(p)); m = 1
    while m*lp <= UMAX: _XPP.append(m*lp); _LW.append(lp); m += 1
_XPP = np.array(_XPP); _o = np.argsort(_XPP); _XPP=_XPP[_o]
_LW = np.array(_LW)[_o]

def primes_F_eng(g, F):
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

def bump_np(t):
    o = np.zeros_like(t); s = np.abs(t) < 1.0
    o[s] = np.exp(1.0-1.0/(1.0-t[s]**2)); return o

# soft mode at lam^2 = 36 (identical pipeline to 030/032)
lam2 = 36
ell = float(np.log(np.sqrt(float(lam2))))
fam = [bump_np(x/ell)]
for k in range(1, 6):
    fam.append(bump_np(x/ell)*np.cos(k*np.pi*x/ell))
    fam.append(bump_np(x/ell)*np.sin(k*np.pi*x/ell))
nmode = len(fam); stars = [star(F) for F in fam]
Q = np.zeros((nmode,nmode)); G = np.zeros((nmode,nmode))
bnd_e = np.zeros((nmode,nmode)); pr_e = np.zeros((nmode,nmode)); ar_e = np.zeros((nmode,nmode))
for i in range(nmode):
    for j in range(i, nmode):
        t, Fc = conv(stars[i], fam[j])
        b_ = np.real(mellin_at(t,Fc,0.0)+mellin_at(t,Fc,1.0))
        p_ = primes_F_eng(t,Fc); a_ = W_arch_eng(t,Fc)
        bnd_e[i,j]=bnd_e[j,i]=b_; pr_e[i,j]=pr_e[j,i]=p_; ar_e[i,j]=ar_e[j,i]=a_
        Q[i,j]=Q[j,i]= b_ - p_ - a_
        G[i,j]=G[j,i]= float(np.trapezoid(fam[i]*fam[j], x))
Lc = np.linalg.inv(np.linalg.cholesky(G))
ww = eigh(Lc @ Q @ Lc.T)
mu_eng = ww[0][0]
a = Lc.T @ ww[1][:,0]
json.dump([float(v) for v in a], open(os.path.join(OUT,"032b_softmode_lam36.json"),"w"))
print(f"engine: mu(lam^2=36) = {mu_eng:+.6e}   (030 said +5.522e-04)")
assert abs(mu_eng - 5.522e-4) < 0.02*5.522e-4
b_eng = float(a @ bnd_e @ a); p_eng = float(a @ pr_e @ a); A_eng = float(a @ ar_e @ a)
print(f"engine pieces at the soft mode: boundary={b_eng:+.8e}  primes={p_eng:+.8e}  arch={A_eng:+.8e}")
print(f"engine Q(f,f) = {b_eng - p_eng - A_eng:+.8e}\n")

# --------------------------------------------------- precision pipeline (mpmath)
mp.dps = 25
ELL = mpf(ell); A = [mpf(float(v)) for v in a]

def f_mp(xx):
    t = xx/ELL
    if abs(t) >= 1: return mpf(0)
    bu = mexp(1 - 1/(1 - t*t))
    s = A[0]*bu
    for k in range(1, 6):
        s += A[2*k-1]*bu*mcos(k*mpi*xx/ELL) + A[2*k]*bu*msin(k*mpi*xx/ELL)
    return s

# norm check vs engine G-normalization
nrm = mquad(lambda y: f_mp(y)**2, [-ELL, 0, ELL])
print(f"precise ||f||^2 = {float(nrm):.10f}  (engine normalized to 1)")
assert abs(float(nrm) - 1.0) < 1e-3

def F_mp(u):
    # F(u) = INT f(y) f(y+u) e^y dy over the overlap
    lo = max(-ELL, -ELL-u); hi = min(ELL, ELL-u)
    if hi <= lo: return mpf(0)
    return mquad(lambda y: f_mp(y)*f_mp(y+u)*mexp(y), [lo, (lo+hi)/2, hi])

# algebra check: F(-u) = e^u F(u)
for utest in [mpf('0.7'), mpf('1.9'), mpf('3.0')]:
    lhs = F_mp(-utest); rhs = mexp(utest)*F_mp(utest)
    assert abs(lhs-rhs) <= mpf('1e-18')*max(abs(rhs), mpf('1e-10')), (float(lhs), float(rhs))
print("algebra check F(-u) = e^u F(u): PASS")

# boundary = 2 f-hat(0) f-hat(1)
fh0 = mquad(lambda y: f_mp(y), [-ELL, 0, ELL])
fh1 = mquad(lambda y: f_mp(y)*mexp(y), [-ELL, 0, ELL])
b_pre = 2*fh0*fh1
# primes: prime powers n = p^m <= e^{2L} (support of F is [-2L, 2L])
pr_pre = mpf(0)
for n in range(2, int(np.exp(2*ell))+2):
    nn = ZZ(n)
    if nn.is_prime_power():
        p0 = nn.radical()
        u = mlog(mpf(n))
        if u < 2*ELL:
            pr_pre += mlog(mpf(int(p0))) * 2 * F_mp(u)
# arch: (log 4pi + gamma) F(0) + INT_0^inf [2F(x) - 2 e^{-x} F(0)] / (1-e^{-2x}) dx
F0 = F_mp(mpf(0))
def arch_integrand(xx):
    if xx <= 0: return mpf(0)
    Fx = F_mp(xx) if xx < 2*ELL else mpf(0)
    return (2*Fx - 2*mexp(-xx)*F0)/(1 - mexp(-2*xx))
ar_pre = (mlog(4*mpi) + meuler)*F0 \
       + mquad(arch_integrand, [mpf('1e-12'), mpf('0.5'), ELL, 2*ELL]) \
       + mquad(lambda xx: -2*mexp(-xx)*F0/(1-mexp(-2*xx)), [2*ELL, mp.inf])
Q_pre = b_pre - pr_pre - ar_pre
print(f"\nprecise pieces:                 boundary={float(b_pre):+.8e}  primes={float(pr_pre):+.8e}  arch={float(ar_pre):+.8e}")
print(f"precise Q(f,f) = {float(Q_pre):+.8e}")

# zero side at precision: first 40 zeros via mpmath quad, rest from cache+numpy
zs = json.load(open(os.path.join(OUT, "zeros_cache.json")))
def fhat_half(gam):
    g = mpf(float(gam))
    cre = mquad(lambda y: f_mp(y)*mexp(y/2)*mcos(g*y), [-ELL, -ELL/2, 0, ELL/2, ELL])
    cim = mquad(lambda y: f_mp(y)*mexp(y/2)*msin(g*y), [-ELL, -ELL/2, 0, ELL/2, ELL])
    return cre*cre + cim*cim
Z_pre = mpf(0)
for k in range(40):
    Z_pre += 2*fhat_half(zs[k])
# numpy tail k=40.. (negligible but counted)
dxf = 2.0e-4
xf = np.arange(-ell, ell + dxf/2, dxf)
famf = [bump_np(xf/ell)]
for k in range(1, 6):
    famf.append(bump_np(xf/ell)*np.cos(k*np.pi*xf/ell))
    famf.append(bump_np(xf/ell)*np.sin(k*np.pi*xf/ell))
f_fine = sum(float(a[i])*famf[i] for i in range(nmode))
u = f_fine*np.exp(0.5*xf); w_tr = np.full_like(xf, dxf); w_tr[0]=w_tr[-1]=dxf/2
uw = u*w_tr
tail = 0.0
for b0 in range(40, len(zs), 100):
    gb = np.array(zs[b0:b0+100])
    ph = np.outer(gb, xf)
    C = np.cos(ph) @ uw; S = np.sin(ph) @ uw
    tail += float(np.sum(2.0*(C*C+S*S)))
Z_tot = float(Z_pre) + tail
print(f"\nzero side: first-40 (mpmath) = {float(Z_pre):+.8e},  tail 40..1200 (numpy) = {tail:+.3e}")
print(f"zero side TOTAL = {Z_tot:+.8e}")

# ----------------------------------------------------------------- verdict
print("\n" + "="*72)
print(f"  engine  Q(f,f) = {float(mu_eng):+.6e}")
print(f"  precise Q(f,f) = {float(Q_pre):+.6e}")
print(f"  zero side      = {Z_tot:+.6e}")
print("="*72)
dev_identity = abs(float(Q_pre) - Z_tot)
dev_engine   = abs(float(Q_pre) - mu_eng)
print(f"  |precise - zeroside| = {dev_identity:.2e}   (Weil identity at precision)")
print(f"  |precise - engine|   = {dev_engine:.2e}   (the engine's error at this mode)")
if dev_identity < 0.05*abs(Z_tot) + 1e-9 and dev_engine > 10*dev_identity:
    print("""
  VERDICT: ENGINE FLOOR CONFIRMED. The precise form value equals the zero-side
  sum; the engine's mu is dominated by its quadrature/interpolation error.
  => the 028c/030 'measured margin law' c*sqrt(L)/lambda (and the walk-formula
  fit on top of it) measured the ENGINE, not the photon margin. RETRACT both
  as measurements of mu_lambda. The TRUE soft-mode mass sits at gamma_1 (032),
  i.e. mechanism (1) bump-tail -- and the true family minimum is smaller still
  (the engine's eigenvector was contaminated by the error matrix).""")
elif dev_engine < 0.05*abs(mu_eng):
    print("\n  VERDICT: engine confirmed; the 032 zero side has a bug. Find it.")
else:
    print("\n  VERDICT: inconclusive split -- all three disagree; localize per-term.")
