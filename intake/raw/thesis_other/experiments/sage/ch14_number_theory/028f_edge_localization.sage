#!/usr/bin/env sage
# 028f: THE EDGE TEST. Same validated engine, window λ²=13: smooth-interior
# (bump) basis vs edge-touching (sharp V_n, CCM eq 3.21 class) basis.
# If the minimum goes negative ONLY for edge modes, the RH gap (A_λ ≥ 0,
# Theorem P of proof_classical_rh.md) is a boundary term.
import numpy as np
from numpy.linalg import eigh
EULER_GAMMA = float(euler_gamma)
XMIN, XMAX, DX = -40.0, 8.0, 0.0005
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
def star(F):
    return np.exp(-x)*np.interp(-x, x, F, left=0.0, right=0.0)
def bump(t):
    o = np.zeros_like(t); s = np.abs(t) < 1.0
    o[s] = np.exp(1.0-1.0/(1.0-t[s]**2)); return o
ell = float(np.log(np.sqrt(13.0)))
ind = (np.abs(x) <= ell).astype(float)          # sharp window indicator
print("028f EDGE TEST at lambda^2 = 13 (engine: 026c/028-validated)")
for name, base in [("smooth bump (interior)", bump(x/ell)), ("sharp cutoff (edge)", ind)]:
    fam = [base.copy()]
    for k in range(1, 6):
        fam.append(base*np.cos(k*np.pi*x/ell))
        fam.append(base*np.sin(k*np.pi*x/ell))
    n = len(fam); stars = [star(F) for F in fam]
    Q = np.zeros((n,n)); G = np.zeros((n,n))
    for i in range(n):
        for j in range(i, n):
            t, Fc = conv(stars[i], fam[j])
            Q[i,j] = Q[j,i] = (np.real(mellin_at(t,Fc,0.0)+mellin_at(t,Fc,1.0))
                               - primes_F(t,Fc) - W_arch(t,Fc))
            G[i,j] = G[j,i] = float(np.trapezoid(fam[i]*fam[j], x))  # L2(d*u)=dx norm
    evQ = eigh(Q)[0]
    # generalized: mu-estimates = eig(Q, G)
    Ginv_half = np.linalg.inv(np.linalg.cholesky(G))
    M = Ginv_half @ Q @ Ginv_half.T
    evM = eigh(M)[0]
    print(f"  {name:24s} raw min eig: {evQ[0]:+10.6f}   mu-normalized min: {evM[0]:+10.6f}")
    print(f"  {'':24s} next: " + " ".join(f"{e:+9.5f}" for e in evM[1:4]))
