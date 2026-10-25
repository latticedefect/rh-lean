#!/usr/bin/env sage
# 029b: THE SUSY TEST. rho(x) = (1/2)[1/(2sinh(x/2)) + 1/(2cosh(x/2))] (B+F mix,
# verified in 029) suggests the archimedean protection is an unbroken SUSY:
# A = {Q,Q+} ==> E0 = 0 exactly, zero slack. Signature: the windowed even/odd
# (boson/fermion) ground energies are EXACTLY paired. Measure the SUSY-breaking
# delta(lambda) = E0_even - E0_odd for (a) archimedean-only and (b) the full
# audit, across windows. Unbroken SUSY = delta -> 0 (or = 0 within engine floor).
import numpy as np
from numpy.linalg import eigh
EULER_GAMMA = float(euler_gamma)
XMIN, XMAX, DX = -40.0, 8.0, 0.001
x = np.arange(XMIN, XMAX + DX/2, DX); NX = len(x)
def mellin_at(g, F, z): return np.trapezoid(F*np.exp(np.clip(z*g,-700,60)), g)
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
_XPP,_LW = [],[]
for p in prime_range(2, 5000):
    lp = float(np.log(p)); m = 1
    while m*lp <= 8.5: _XPP.append(m*lp); _LW.append(lp); m += 1
_XPP = np.array(_XPP); _o = np.argsort(_XPP); _XPP=_XPP[_o]
_LW = np.array(_LW)[_o]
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
print("029b SUSY PAIRING: E0(even) vs E0(odd), arch-only and full audit")
print("  lam^2   E0e(arch)   E0o(arch)   delta(arch)    E0e(full)   E0o(full)   delta(full)")
K = 6
for lam2 in [4, 13, 36, 100, 400]:
    ell = float(np.log(np.sqrt(float(lam2))))
    b = bump(x/ell)
    evens = [b] + [b*np.cos(k*np.pi*x/ell) for k in range(1, K+1)]
    odds  = [b*np.sin(k*np.pi*x/ell) for k in range(1, K+1)]
    out = []
    for fam in [evens, odds]:
        n = len(fam); stars = [star(F) for F in fam]
        Qa = np.zeros((n,n)); Qf = np.zeros((n,n)); G = np.zeros((n,n))
        for i in range(n):
            for j in range(i, n):
                t, Fc = conv(stars[i], fam[j])
                bnd = np.real(mellin_at(t,Fc,0.0)+mellin_at(t,Fc,1.0))
                ar  = W_arch(t,Fc)
                Qa[i,j]=Qa[j,i]= bnd - ar
                Qf[i,j]=Qf[j,i]= bnd - ar - primes_F(t,Fc)
                G[i,j]=G[j,i]= float(np.trapezoid(fam[i]*fam[j], x))
        L = np.linalg.inv(np.linalg.cholesky(G))
        ea = eigh(L @ Qa @ L.T)[0][0]; ef = eigh(L @ Qf @ L.T)[0][0]
        out.append((ea, ef))
    (eae, efe), (eao, efo) = out
    print(f"  {lam2:5d}  {eae:+.6f}  {eao:+.6f}  {eae-eao:+.2e}    "
          f"{efe:+.6f}  {efo:+.6f}  {efe-efo:+.2e}", flush=True)
print("\n  rho(-x) = (1/2)(B - F) check (Witten-flip under reflection):")
for xv in [0.5, 1.0, 2.0]:
    lhs = np.exp(-xv/2)/(np.exp(xv)-np.exp(-xv))
    rhs = 0.5*(1/(2*np.sinh(xv/2)) - 1/(2*np.cosh(xv/2)))
    print(f"   x={xv}: rho(-x)={lhs:.8f}  (B-F)/2={rhs:.8f}  match={abs(lhs-rhs)<1e-12}")
