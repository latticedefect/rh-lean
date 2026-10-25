#!/usr/bin/env sage
# 064: THE WHOLE TEST — the assembled program's quantitative joints.
# REGISTERED: (A) Kepler-stiffness: kappa ~ (lam^2)^{3/2} tail =>
# PREDICTIONS kappa(36) = 1.114, kappa(50) = 1.824 (from kappa(25) = 0.6449).
# (B) shear joint: off-line misfit matrix concentrates OFF the pole plane
# (Weyl/traceless damage). (C) linear-potential joint: the canonical
# counterterm (058C) = the steady soliton's linear f — cited.
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.interpolate import CubicSpline
from scipy.linalg import null_space
OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma)
ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
GLN, GLW = np.polynomial.legendre.leggauss(12)
KTRIG = 12; NM = 2*KTRIG+1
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
    return sorted(out)
def build(lam2):
    ell=float(np.log(np.sqrt(lam2))); NG=16001
    y=np.linspace(-ell,ell,NG); dy=y[1]-y[0]
    Mg=modes_on(y,ell)*np.exp(0.5*y)[None,:]
    wtr=np.full(NG,dy); wtr[0]=wtr[-1]=dy/2
    G=(Mg*wtr)@Mg.T; G=(G+G.T)/2
    NF=int(2**np.ceil(np.log2(2*NG))); FT=rfft(Mg,NF)
    CORR=np.empty((NM,NM,NG))
    for i in range(NM):
        cci=irfft(np.conj(FT[i])[None,:]*FT,NF,axis=1)*dy
        CORR[i]=cci[:,:NG]
    upos=np.arange(NG)*dy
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
    e=np.linspace(0.0,2*ell,NPAN+1)
    m=(e[1:]+e[:-1])/2; h=(e[1:]-e[:-1])/2
    xn=(m[:,None]+h[:,None]*GLN[None,:]).ravel(); wn=(h[:,None]*GLW[None,:]).ravel()
    den=1-np.exp(-2*xn); e2=np.exp(-0.5*xn); e1=np.exp(-xn)
    for i in range(NM):
        for j in range(i,NM):
            cs=spl[i][j](xn)+spl[j][i](xn)
            v=float(np.sum(wn*(e2*cs-2*e1*G[i,j])/den))
            MA[i,j]+=v
            if j>i: MA[j,i]+=v
    MA=(MA+MA.T)/2
    return ell,G,MB-MP-MA,fh0,fh1
def Vt(gam,eps,ell):
    om=gam+KTRIG*np.pi/ell+2.0
    NP=max(8,int(np.ceil(2*ell*om/np.pi)))
    ed=np.linspace(-ell,ell,NP+1)
    mm=(ed[1:]+ed[:-1])/2; hh=(ed[1:]-ed[:-1])/2
    yn=(mm[:,None]+hh[:,None]*GLN[None,:]).ravel()
    wl=(hh[:,None]*GLW[None,:]).ravel()
    M=modes_on(yn,ell)
    base=wl*np.exp((0.5+eps)*yn)
    return (M@(base*np.cos(gam*yn)))+1j*(M@(base*np.sin(gam*yn)))
print("="*70)
print("064: THE WHOLE TEST")
print("="*70)
print("\n(A) Kepler-stiffness forward predictions: kappa(36)=1.114, kappa(50)=1.824")
res={}
for lam2 in [36.0, 50.0]:
    ell,G,A,fh0,fh1 = build(lam2)
    sc=max(1.0,np.max(np.abs(A)))
    Agr=np.zeros((NM,NM)); quiet=0; terms=[]
    for k in range(len(ZS)):
        Vk=Vt(ZS[k],0.0,ell)
        T=2.0*np.real(np.outer(np.conj(Vk),Vk))
        terms.append(T); Agr+=T
        quiet=quiet+1 if np.max(np.abs(T))<1e-13*sc else 0
        if quiet>=8: break
    dev=np.max(np.abs(A-Agr)); assert dev<3e-6*sc
    gam=float(ZS[0]); mis=[]
    for b in [0.52,0.55,0.60]:
        eps=b-0.5
        Vp=Vt(gam,eps,ell); Vm=Vt(gam,-eps,ell)
        Q=np.real(np.outer(np.conj(Vp),Vm)+np.outer(np.conj(Vm),Vp))
        mis.append(float(np.max(np.abs(Agr-terms[0]+Q-A))))
    eps2=np.array([0.0004,0.0025,0.01])
    kap=float(np.polyfit(eps2,np.array(mis),1)[0])
    res[lam2]=kap
    pred = {36.0: 1.114, 50.0: 1.824}[lam2]
    print("   lam^2=%2.0f : kappa = %.4f  (predicted %.3f ; dev %+.1f%%)  [rail %.1e]"
          % (lam2, kap, pred, 100*(kap/pred-1), dev))
print("\n(B) shear joint: pole-plane fraction of the off-line misfit (beta=0.6):")
for lam2 in [6.5, 25.0]:
    ell,G,A,fh0,fh1 = build(lam2)
    sc=max(1.0,np.max(np.abs(A)))
    Agr=np.zeros((NM,NM)); quiet=0; terms=[]
    for k in range(len(ZS)):
        Vk=Vt(ZS[k],0.0,ell)
        T=2.0*np.real(np.outer(np.conj(Vk),Vk))
        terms.append(T); Agr+=T
        quiet=quiet+1 if np.max(np.abs(T))<1e-13*sc else 0
        if quiet>=8: break
    gam=float(ZS[0]); eps=0.1
    Vp=Vt(gam,eps,ell); Vm=Vt(gam,-eps,ell)
    Q=np.real(np.outer(np.conj(Vp),Vm)+np.outer(np.conj(Vm),Vp))
    D=Agr-terms[0]+Q-A
    Lc=np.linalg.inv(np.linalg.cholesky(G))
    H=Lc@D@Lc.T; H=(H+H.T)/2
    c0=Lc@fh0; c1=Lc@fh1
    Qp,_=np.linalg.qr(np.vstack([c0,c1]).T)
    Hpp=Qp.T@H@Qp
    fr=float(np.sum(Hpp**2)/np.sum(H**2))
    print("   lam^2=%4.1f : pole-plane (compression) fraction = %.4f -> %s"
          % (lam2, fr, "SHEAR-dominated (off-pole)" if fr<0.2 else "mixed/compression"))
print("\n(C) linear-potential joint: the counterterm is canonical/linear in")
print("    log-Lambda with NO excess (058C table) = Thm 4's steady linear f. CITED.")
json.dump({str(k): float(v) for k,v in res.items()},
          open(os.path.join(OUT,"064_whole_test.json"),"w"), indent=1, default=float)
print("\n[JSON -> _out/064_whole_test.json]")
