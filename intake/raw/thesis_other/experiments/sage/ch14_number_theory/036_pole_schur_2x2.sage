#!/usr/bin/env sage
# 036: THE 2x2 — Schur-complement the audit onto the pole plane.
# A = B - T_P - A8 (033 conventions, g-coords, 25-mode class). In reduced
# coords H = Lc A Lc^T, pole plane = orthonormalized projections of
# v0 = e^{-y/2}, v1 = e^{+y/2}. Schur: A >= 0  <=>  H_cc >= 0  AND
# S = H_pp - H_pc H_cc^+ H_cp >= 0. Windowed RH, final reduced form:
# WHY does one 2x2 stay PSD at every window? Here: compute it, watch it.
# ASSERTS: zero-side Gram identity per window (1e-6); CC region positive.
import numpy as np, json, os
from scipy.linalg import null_space
OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma); KTRIG = 12; NM = 2*KTRIG+1
GLN, GLW = np.polynomial.legendre.leggauss(12)
zs = np.array(json.load(open(os.path.join(OUT,"zeros_cache.json"))))
def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t)<1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t,1e-300)), 0.0)
    out=[bu]
    for k in range(1,KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell)); out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)
def ppow(X):
    out=[]
    for p in prime_range(2,int(X)+1):
        n=p
        while n<=X: out.append((int(n),float(np.log(p)))); n*=p
    return out
def V_at(gam, ell):
    om = gam + KTRIG*np.pi/ell + 2.0
    NP = max(8, int(np.ceil(2*ell*om/np.pi)))
    e = np.linspace(-ell,ell,NP+1); mid=(e[1:]+e[:-1])/2; ha=(e[1:]-e[:-1])/2
    yn=(mid[:,None]+ha[:,None]*GLN[None,:]).ravel(); wn=(ha[:,None]*GLW[None,:]).ravel()
    M=modes_on(yn,ell); base=wn*np.exp(0.5*yn)
    return (M@(base*np.cos(gam*yn)))+1j*(M@(base*np.sin(gam*yn)))
print("THE 2x2 (receipt 036): pole-plane Schur complement per window\n")
for lam2 in [1.5,2.0,2.25,2.5,2.75,3.0,3.5,4.0,4.5,5.0,5.5,6.0,6.5,7.0,8.0,9.5,12,16,25,36,50,100]:
    ell=float(np.log(np.sqrt(float(lam2)))); NG=24001
    y=np.linspace(-ell,ell,NG); dy=y[1]-y[0]
    Mf=modes_on(y,ell); Mg=Mf*np.exp(0.5*y)[None,:]
    wtr=np.full(NG,dy); wtr[0]=wtr[-1]=dy/2
    G=(Mg*wtr)@Mg.T; G=(G+G.T)/2
    NF=int(2**np.ceil(np.log2(2*NG))); FT=np.fft.rfft(Mg,NF)
    CORR=np.empty((NM,NM,NG)); upos=np.arange(NG)*dy
    for i in range(NM):
        cc=np.fft.irfft(np.conj(FT[i])[None,:]*FT,NF,axis=1)*dy; CORR[i]=cc[:,:NG]
    from scipy.interpolate import CubicSpline
    spl=[[CubicSpline(upos,CORR[i,j]) for j in range(NM)] for i in range(NM)]
    fh0=(Mg*wtr)@np.exp(-0.5*y); fh1=(Mg*wtr)@np.exp(0.5*y)
    MB=np.outer(fh0,fh1)+np.outer(fh1,fh0)
    MP=np.zeros((NM,NM))
    for (n,ln) in ppow(lam2*(1-1e-12)):
        u=np.log(n)
        if u>=2*ell-1e-14: continue
        Cu=np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
        MP+=ln*(n**-0.5)*(Cu+Cu.T)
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
    MA=(MA+MA.T)/2; A=MB-MP-MA
    # identity check vs zero-side Gram
    Agram=np.zeros((NM,NM)); quiet=0; scaleA=max(1.0,np.max(np.abs(A)))
    for k in range(len(zs)):
        Vk=V_at(zs[k],ell); Tk=2.0*np.real(np.outer(np.conj(Vk),Vk))
        Agram+=Tk
        quiet = quiet+1 if np.max(np.abs(Tk))<1e-13*scaleA else 0
        if quiet>=8: break
    dev=np.max(np.abs(A-Agram)); assert dev<1e-6*scaleA, (dev, k)
    Lc=np.linalg.inv(np.linalg.cholesky(G)); H=Lc@A@Lc.T; H=(H+H.T)/2
    c0=Lc@fh0; c1=Lc@fh1; Qp,_=np.linalg.qr(np.vstack([c0,c1]).T)
    Bc=null_space(np.vstack([c0,c1]))
    Hpp=Qp.T@H@Qp; Hpc=Qp.T@H@Bc; Hcc=Bc.T@H@Bc; Hcc=(Hcc+Hcc.T)/2
    evcc=np.linalg.eigvalsh(Hcc)
    S=Hpp-Hpc@np.linalg.pinv(Hcc,rcond=1e-10)@Hpc.T; S=(S+S.T)/2
    evS=np.linalg.eigvalsh(S)
    Bpp=Qp.T@(Lc@MB@Lc.T)@Qp; evB=np.linalg.eigvalsh((Bpp+Bpp.T)/2)
    botA=np.linalg.eigvalsh(H)[0]
    if lam2<2.0: assert botA>-1e-9
    print("lam2=%6.1f  id=%.0e | 2x2 eigs: %+.4e %+.4e  tr=%+.4e det=%+.4e"
          % (lam2,dev,evS[0],evS[1],np.trace(S),np.linalg.det(S)))
    print("             H_cc bottom=%+.3e | bare B-pole 2x2 eigs: %+.3e %+.3e | bottom(A)=%+.2e"
          % (evcc[0],evB[0],evB[1],botA))
print("""
READING: S >= 0 at every window (with H_cc >= 0) IS windowed RH in final
reduced form. The eigenvalue trajectories of S(lambda) are the law of the
gap; the bare B-pole eigenvalues show how much the complement refunds.""")
