#!/usr/bin/env sage
# 030: SHOT ON GOAL. Mechanism claim: the windowed photon margin is the
# soft mode's Mellin tail evaluated at the first zero across the zero-free
# strip: ln(min) ~ a - 2c*sqrt(L*gamma_eff), L = log(lambda), gamma_eff ~ gamma_1.
# Alternative (028c fit): pure power ln(min) ~ a - s*L.  The two diverge for
# L > ~3.5. Extended sweep decides. MISS CONDITION: power law keeps winning,
# or gamma_eff lands far from 14.
import numpy as np
from numpy.linalg import eigh
EULER_GAMMA = float(euler_gamma)
XMIN, XMAX, DX = -40.0, 16.8, 0.001
x = np.arange(XMIN, XMAX + DX/2, DX); NX = len(x)
def mellin_at(g, F, z):
    # restrict to true support: kills FFT tail noise amplified by e^{zt}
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
print("building prime table to e^16.8 ...", flush=True)
_XPP,_LW = [],[]
for p in prime_range(2, int(np.exp(16.8))+2):
    lp = float(np.log(p)); m = 1
    while m*lp <= 16.8: _XPP.append(m*lp); _LW.append(lp); m += 1
_XPP = np.array(_XPP); _o = np.argsort(_XPP); _XPP=_XPP[_o]
_LW = np.array(_LW)[_o]
print(f"  {len(_XPP)} prime powers", flush=True)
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
print("sweep:", flush=True)
LAM2 = [36, 100, 400, 900, 2500, 6400, 14400]
res = []
for lam2 in LAM2:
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
    mu = eigh(Lc @ Q @ Lc.T)[0][0]
    res.append((ell, mu))
    print(f"  lam^2={lam2:6d}  L={ell:.3f}  mu_min={mu:+.3e}", flush=True)
L = np.array([r[0] for r in res]); M = np.array([r[1] for r in res])
ok = M > 0
lnM = np.log(M[ok]); Lv = L[ok]
# fit 1: power law lnM = a - s*L
A1 = np.vstack([np.ones_like(Lv), -Lv]).T
c1, res1 = np.linalg.lstsq(A1, lnM, rcond=None)[:2]
pred1 = A1 @ c1
# fit 2: tail law lnM = a - b*sqrt(L)
A2 = np.vstack([np.ones_like(Lv), -np.sqrt(Lv)]).T
c2, res2 = np.linalg.lstsq(A2, lnM, rcond=None)[:2]
pred2 = A2 @ c2
ss = lambda p: float(np.sum((lnM-p)**2))
print(f"\n  POWER  law: s = {c1[1]:.3f},  SSE = {ss(pred1):.4f}")
print(f"  TAIL   law: b = {c2[1]:.3f},  SSE = {ss(pred2):.4f}")
# gamma_eff: for the standard bump, |f-hat(t)| ~ exp(-c*sqrt(L*t)) with c ~ 2*sqrt(2)*... 
# extract via b = 2*c_b*sqrt(gamma_eff); calibrate c_b from the bump itself:
# numerically: transform of bump(x/L)cos(5pi x/L) at distance d: measure once at L=3
ellc = 3.0; fb = bump(x/ellc)*np.cos(5*np.pi*x/ellc)
tgrid = np.linspace(0, 40, 4001)
ft = np.array([abs(np.trapezoid(fb*np.exp(0.5*x)*np.cos(tt*x), x)) for tt in tgrid])
ft = ft/ft.max()
# fit ln ft ~ -c_b * sqrt(ellc * (t - t5)) beyond the peak
t5 = 5*np.pi/ellc
sel = (tgrid > t5 + 2) & (ft > 1e-12)
cb = np.polyfit(np.sqrt(ellc*(tgrid[sel]-t5)), np.log(ft[sel]), 1)[0]
print(f"  bump tail constant c_b = {-cb:.3f}  (per sqrt(L*d))")
gamma_eff = (c2[1]/(2*(-cb)))**2
print(f"  => gamma_eff = (b/(2 c_b))^2 = {gamma_eff:.2f}   [prediction: ~14.13]")
