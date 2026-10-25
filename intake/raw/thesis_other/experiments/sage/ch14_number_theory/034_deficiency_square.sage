#!/usr/bin/env sage
# 034: THE DEFICIENCY SQUARE at S = {inf, 2} — Connes' compression built.
# B_Lam = numerical prolates (f, fhat supported in [-Lam, Lam]) tensor 1_{Z2};
# codim-2: f(0) = 0, INT f = 0; the orbit map (the Z2 cutoff gives the
# HALF-ladder; Mellin side: E = the local Euler factor (1 - 2^{-s})^{-1}):
#   (E f)(y) = 2 e^{y/2} SUM_{n>=0} f(2^n e^y),  restricted to [-L, L].
# Deficiency D = window (-) span(E B_{Lam,0});
#   Delta(h* star h) = Tr((S - P_EB) V(h)*V(h)) = 2L||h||^2 - SUM_i ||h conv w_i||^2
# — MANIFESTLY >= 0 once P <= S (E-images window-cut). ACCEPTANCE:
# (i) Delta-Gram PSD on the test class; (iii) its bottom vs the p=2-only
# windowed audit A_2 on the same class (033 machinery, channels {2^m}).
import numpy as np
from scipy.interpolate import CubicSpline
EULER_GAMMA = float(euler_gamma)
KTRIG=8; NM=2*KTRIG+1
GLN,GLW=np.polynomial.legendre.leggauss(12)
def bump(t):
    o=np.zeros_like(t); s=np.abs(t)<1.0
    o[s]=np.exp(1.0-1.0/(1.0-t[s]**2)); return o
def modes_on(y,ell):
    t=y/ell; bu=np.where(np.abs(t)<1.0,np.exp(1.0-1.0/np.maximum(1.0-t*t,1e-300)),0.0)
    out=[bu]
    for k in range(1,KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell)); out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)
print("THE DEFICIENCY SQUARE (receipt 034), S = {inf, 2}\n")
for Lam in [4.0, 8.0]:
    L=float(np.log(Lam))
    # ---- 1. prolates on the x-line ----
    NX=int(1600); X=1.4*Lam+1.0
    x=np.linspace(-X,X,NX); dx=x[1]-x[0]
    Px=(np.abs(x)<=Lam).astype(float)
    D=x[:,None]-x[None,:]
    B=np.where(np.abs(D)<1e-12, 2*Lam, np.sin(2*np.pi*Lam*D)/(np.pi*D))*dx
    M=Px[:,None]*B*Px[None,:]
    Rv=np.eye(NX)[::-1]
    M=(M+M.T)/2; M=(M+Rv@M@Rv)/2          # even-sector symmetrization
    Me=(M+Rv@M)/2                          # project columns onto even
    ev,evec=np.linalg.eigh((Me+Me.T)/2)
    sel=ev>0.5
    V=evec[:,sel]
    # enforce evenness explicitly
    V=(V+V[::-1,:])/2
    nv=np.sqrt((V*V).sum(axis=0))
    V=V[:,nv>1e-8]/nv[nv>1e-8]
    # codim-2: f(0)=0 and INT f=0 within the span
    i0=NX//2
    c1=V[i0,:].copy(); c2=(V.sum(axis=0)*dx)
    Cm=np.vstack([c1,c2])
    from scipy.linalg import null_space
    NSm=null_space(Cm)
    V0=V@NSm                                  # B_{Lam,0} basis (x-grid, even, codim-2)
    K=V0.shape[1]
    # ---- 2. E-map onto the y-window ----
    NG=1601; y=np.linspace(-L,L,NG); dy=y[1]-y[0]
    # FULL 2-adic bi-cutoff: levels k in [-K2, K2]; nested half-ladders'
    # span = the individual dyadic dilates e^{y/2} f(2^m e^y), m >= -K2.
    K2=int(np.floor(np.log2(Lam)))
    nmax=int(np.ceil(2*L/np.log(2)))+2
    cols=[]
    for m in range(-K2, nmax+1):
        xx=(2.0**m)*np.exp(y)
        inside=np.abs(xx)<=X
        idx=np.clip(((xx+X)/dx),0,NX-1)
        lo=np.floor(idx).astype(int); fr=idx-lo
        hi=np.clip(lo+1,0,NX-1)
        samp=(1-fr)[:,None]*V0[lo,:]+fr[:,None]*V0[hi,:]
        samp[~inside,:]=0.0
        cols.append(np.exp(y/2)[:,None]*samp)
    Wmat=np.concatenate(cols,axis=1)
    # orthonormalize EB within the window (L2(dy))
    G_EB=(Wmat*dy).T@Wmat
    evg,evv=np.linalg.eigh((G_EB+G_EB.T)/2)
    good=evg>1e-8*evg.max()
    Worth=Wmat@(evv[:,good]/np.sqrt(evg[good]))   # ON basis w_k(y), K' columns
    Kp=Worth.shape[1]
    # ---- 3. test class + Delta-Gram ----
    ell=L
    Mg=modes_on(y,ell)                            # h_i(y) (NOT e^{y/2}-weighted: h on C_S)
    wtr=np.full(NG,dy); wtr[0]=wtr[-1]=dy/2
    Gh=(Mg*wtr)@Mg.T
    # convolutions h_i conv w_k on extended grid
    NF=int(2**np.ceil(np.log2(3*NG)))
    FH=np.fft.rfft(Mg,NF); FW=np.fft.rfft(Worth.T,NF)
    T_P=np.zeros((NM,NM))
    for k in range(Kp):
        conv=np.fft.irfft(FH*FW[k][None,:],NF)*dy     # (h_i conv w_k)(s)
        T_P+=(conv*dy)@conv.T
    Delta=2*L*Gh - T_P; Delta=(Delta+Delta.T)/2
    Lc=np.linalg.inv(np.linalg.cholesky(Gh+1e-14*np.eye(NM)))
    evD=np.linalg.eigvalsh(Lc@Delta@Lc.T)
    # ---- 4. the p=2-only audit on the same class (starred form, g-coords) ----
    Mgg=Mg*np.exp(0.5*y)[None,:]
    Gg=(Mgg*wtr)@Mgg.T
    NF2=int(2**np.ceil(np.log2(2*NG)))
    FT=np.fft.rfft(Mgg,NF2)
    CORR=np.empty((NM,NM,NG)); upos=np.arange(NG)*dy
    for i in range(NM):
        cc=np.fft.irfft(np.conj(FT[i])[None,:]*FT,NF2,axis=1)*dy; CORR[i]=cc[:,:NG]
    spl=[[CubicSpline(upos,CORR[i,j]) for j in range(NM)] for i in range(NM)]
    MP2=np.zeros((NM,NM)); m=1
    while m*np.log(2)<2*L-1e-12:
        u=m*np.log(2)
        Cu=np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
        MP2+=np.log(2.0)*(2.0**(-m/2.0))*(Cu+Cu.T); m+=1
    MA=(np.log(4*np.pi)+EULER_GAMMA)*Gg-2*np.arctanh(np.exp(-2*L))*Gg
    NPAN=max(40,int(np.ceil(2*L/0.05)))
    e=np.linspace(0.0,2*L,NPAN+1); mid=(e[1:]+e[:-1])/2; ha=(e[1:]-e[:-1])/2
    xn=(mid[:,None]+ha[:,None]*GLN[None,:]).ravel(); wn=(ha[:,None]*GLW[None,:]).ravel()
    den=1.0-np.exp(-2*xn); e2=np.exp(-0.5*xn); e1=np.exp(-xn)
    for i in range(NM):
        for j in range(i,NM):
            cs=spl[i][j](xn)+spl[j][i](xn)
            v=float(np.sum(wn*(e2*cs-2*e1*Gg[i,j])/den))
            MA[i,j]+=v
            if j>i: MA[j,i]+=v
    MA=(MA+MA.T)/2
    fh0=(Mgg*wtr)@np.exp(-0.5*y); fh1=(Mgg*wtr)@np.exp(0.5*y)
    MB=np.outer(fh0,fh1)+np.outer(fh1,fh0)
    A2=MB-MP2-MA
    Lc2=np.linalg.inv(np.linalg.cholesky(Gg))
    evA=np.linalg.eigvalsh(Lc2@A2@Lc2.T)
    print("Lam=%4.0f  L=%.3f | prolates(even,0): K=%d -> EB dim %d of window" % (Lam,L,K,Kp))
    print("   Delta-Gram eigs: bottom %+0.4e   next %+0.4e   top %+0.4e   [PSD: %s]"
          % (evD[0],evD[1],evD[-1], "YES" if evD[0]>-1e-9 else "no"))
    print("   p=2-audit A2:    bottom %+0.4e   next %+0.4e   top %+0.4e"
          % (evA[0],evA[1],evA[-1]))
    # discovery: the bump-mode values across the two sides
    i0m=0
    print("   bump: Delta-2L||h||^2 = %+.5f   vs  -(pr2+arch) = %+.5f   (S-local Thm-4 target)"
          % (Delta[i0m,i0m]-2*L*Gh[i0m,i0m], -(MP2[i0m,i0m]+MA[i0m,i0m])))
    print()
print("""READING: Delta-Gram PSD = the compression positivity, exhibited on the
class; the Delta vs A2 comparison columns identify the convention map
(counterterm + D-term) between the deficiency square and the audit.""")
