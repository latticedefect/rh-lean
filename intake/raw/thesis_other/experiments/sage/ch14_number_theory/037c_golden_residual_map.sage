#!/usr/bin/env sage
# 037c: THE RESIDUAL MAP OVER Q(sqrt5) — 033's construction on the golden
# alphabet. A_K = [B + log5*G] - T_P^K - 2*A8; per-channel squares d_n with
# ab = n^{-1/2} (symmetric split) reproduce T_P^K cross terms exactly;
# R_K = B + log5*G - 2*A8 - D_K. The golden alphabet: split p doubled,
# inert p EVEN POWERS ONLY (2,3,7,13 odd flips cancelled), 5 once.
# COMPARE bottom(R_K)/e^L vs the zeta audit's ~ -1.8 (033).
import numpy as np, json, os
from scipy.interpolate import CubicSpline
OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma); KTRIG = 12; NM = 2*KTRIG+1
GLN, GLW = np.polynomial.legendre.leggauss(12)
def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t)<1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t,1e-300)), 0.0)
    out=[bu]
    for k in range(1,KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell)); out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)
def chK(p,m):
    if p==5: return 1.0
    return 2.0 if (kronecker_symbol(p,5)==1 or m%2==0) else 0.0
def ppow(X):
    out=[]
    for p in prime_range(2,int(X)+1):
        n=p; m=1
        while n<=X: out.append((int(p),m,int(n),float(np.log(p)))); n*=p; m+=1
    return out
print("GOLDEN RESIDUAL MAP (receipt 037c): R_K = B + log5*G - 2*A8 - D_K\n")
print("%8s %7s | %12s %12s | %s" % ("lam2","L","bot(R_K)","R_K/e^L","zeta 033: ~-1.8 at best split"))
for lam2 in [2.5, 4.5, 9.5, 16, 36, 100]:
    ell=float(np.log(np.sqrt(float(lam2)))); NG=24001
    y=np.linspace(-ell,ell,NG); dy=y[1]-y[0]
    Mg=modes_on(y,ell)*np.exp(0.5*y)[None,:]
    wtr=np.full(NG,dy); wtr[0]=wtr[-1]=dy/2
    G=(Mg*wtr)@Mg.T; G=(G+G.T)/2
    NF=int(2**np.ceil(np.log2(2*NG))); FT=np.fft.rfft(Mg,NF)
    CORR=np.empty((NM,NM,NG)); upos=np.arange(NG)*dy
    for i in range(NM):
        cc=np.fft.irfft(np.conj(FT[i])[None,:]*FT,NF,axis=1)*dy; CORR[i]=cc[:,:NG]
    spl=[[CubicSpline(upos,CORR[i,j]) for j in range(NM)] for i in range(NM)]
    cum=np.cumsum((Mg*wtr)[:,None,:]*Mg[None,:,:],axis=2); full=cum[:,:,-1]
    def partial(c):
        idx=int(round((c+ell)/dy)); idx=min(max(idx,0),NG-1); return cum[:,:,idx]
    DK=np.zeros((NM,NM)); nch=0
    for (p,m,n,ln) in ppow(lam2*(1-1e-12)):
        u=np.log(n)
        if u>=2*ell-1e-14: continue
        lamK=chK(p,m)*ln
        if lamK==0.0: continue
        nch+=1
        DK+=lamK*(n**-0.5)*(partial(ell-u)+(full-partial(-ell+u)))
    MA=(np.log(4*np.pi)+EULER_GAMMA)*G-2*np.arctanh(np.exp(-2*ell))*G
    NPAN=max(40,int(np.ceil(2*ell/0.05)))
    e=np.linspace(0.0,2*ell,NPAN+1); mid=(e[1:]+e[:-1])/2; ha=(e[1:]-e[:-1])/2
    xn=(mid[:,None]+ha[:,None]*GLN[None,:]).ravel(); wn=(ha[:,None]*GLW[None,:]).ravel()
    den=1.0-np.exp(-2*xn); e2=np.exp(-0.5*xn); e1=np.exp(-xn)
    for i in range(NM):
        for j in range(i,NM):
            cs=spl[i][j](xn)+spl[j][i](xn)
            v=float(np.sum(wn*(e2*cs-2*e1*G[i,j])/den))
            MA[i,j]+=v
            if j>i: MA[j,i]+=v
    MA=(MA+MA.T)/2
    fh0=(Mg*wtr)@np.exp(-0.5*y); fh1=(Mg*wtr)@np.exp(0.5*y)
    MB=np.outer(fh0,fh1)+np.outer(fh1,fh0)
    RK=MB+np.log(5.0)*G-2.0*MA-DK
    Lc=np.linalg.inv(np.linalg.cholesky(G)); H=Lc@RK@Lc.T
    ev=np.linalg.eigvalsh((H+H.T)/2)
    print("%8.1f %7.3f | %+12.4e %+12.4f | channels=%d" %
          (lam2, ell, ev[0], ev[0]/np.exp(ell), nch))
print("""
READING: R_K/e^L vs zeta's -1.8 quantifies whether the golden alphabet
(odd inert flips cancelled) reduces the additive-square overdraft.""")
