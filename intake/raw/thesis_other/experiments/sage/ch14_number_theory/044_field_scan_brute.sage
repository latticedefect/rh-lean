#!/usr/bin/env sage
# 044: BRUTE-FORCE FIELD SCAN of the 2x2 decay law. For each real quadratic
# field (fundamental disc D), build the golden-style audit A_K = pole pair
# + log(D)*G - T_P^K - 2*A8 on 5 windows, identity-check vs zeta+chi_D
# zeros, Schur the pole 2x2, record S_soft(lambda); fit p=3/2-fixed rate c
# and best exponent. Correlate c against D, regulator R, class number h.
import numpy as np, json, os
from scipy.linalg import null_space
from scipy.interpolate import CubicSpline
OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma); KTRIG = 12; NM = 2*KTRIG+1
GLN, GLW = np.polynomial.legendre.leggauss(12)
zz = np.array(json.load(open(os.path.join(OUT,"zeros_cache.json"))))
from sage.libs.lcalc.lcalc_Lfunction import Lfunction_from_character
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
        n=p; m=1
        while n<=X: out.append((int(p),m,int(n),float(np.log(p)))); n*=p; m+=1
    return out
def V_at(gam, ell):
    om = gam + KTRIG*np.pi/ell + 2.0
    NP = max(8, int(np.ceil(2*ell*om/np.pi)))
    e = np.linspace(-ell,ell,NP+1); mid=(e[1:]+e[:-1])/2; ha=(e[1:]-e[:-1])/2
    yn=(mid[:,None]+ha[:,None]*GLN[None,:]).ravel(); wn=(ha[:,None]*GLW[None,:]).ravel()
    M=modes_on(yn,ell); base=wn*np.exp(0.5*yn)
    return (M@(base*np.cos(gam*yn)))+1j*(M@(base*np.sin(gam*yn)))
DISCS=[5,8,12,13,17,21,24,28,29,33,37,40,41]
SQFREE={5:5,8:2,12:3,13:13,17:17,21:21,24:6,28:7,29:29,33:33,37:37,40:10,41:41}
results={}
for D in DISCS:
    chi = kronecker_character(D)
    assert chi(-1)==1 and chi.conductor()==D
    zf = os.path.join(OUT, "chiD%d_zeros.json" % D)
    if os.path.exists(zf):
        zD = json.load(open(zf))
    else:
        zD = [float(z) for z in Lfunction_from_character(chi).find_zeros_via_N(300)]
        json.dump(zD, open(zf,"w"))
    zD = np.array(zD)
    def chK(p,m,chi=chi):
        v=int(chi(p))
        if v==0: return 1.0
        return 2.0 if (v==1 or m%2==0) else 0.0
    rows=[]
    for lam2 in [2.5,4.5,7.5,12.0,18.0]:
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
        MPK=np.zeros((NM,NM))
        for (p,m,n,ln) in ppow(lam2*(1-1e-12)):
            u=np.log(n)
            if u>=2*ell-1e-14: continue
            lamK=chK(p,m)*ln
            if lamK==0.0: continue
            Cu=np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
            MPK+=lamK*(n**-0.5)*(Cu+Cu.T)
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
        AK=np.outer(fh0,fh1)+np.outer(fh1,fh0)+np.log(float(D))*G-MPK-2.0*MA
        Agram=np.zeros((NM,NM)); scaleA=max(1.0,np.max(np.abs(AK)))
        for zset in (zz,zD):
            quiet=0
            for k in range(len(zset)):
                Vk=V_at(zset[k],ell); Tk=2.0*np.real(np.outer(np.conj(Vk),Vk))
                Agram+=Tk
                quiet=quiet+1 if np.max(np.abs(Tk))<1e-13*scaleA else 0
                if quiet>=8: break
        dev=np.max(np.abs(AK-Agram)); assert dev<5e-6*scaleA,(D,lam2,dev)
        Lc=np.linalg.inv(np.linalg.cholesky(G)); H=Lc@AK@Lc.T; H=(H+H.T)/2
        c0=Lc@fh0; c1=Lc@fh1; Qp,_=np.linalg.qr(np.vstack([c0,c1]).T)
        Bc=null_space(np.vstack([c0,c1]))
        Hpp=Qp.T@H@Qp; Hpc=Qp.T@H@Bc; Hcc=Bc.T@H@Bc
        S=Hpp-Hpc@np.linalg.pinv((Hcc+Hcc.T)/2,rcond=1e-10)@Hpc.T
        s0=np.linalg.eigvalsh((S+S.T)/2)[0]
        rows.append((lam2,float(s0)))
    ok=[(l,s) for (l,s) in rows if s>1e-12]
    lam=np.array([np.sqrt(l) for (l,s) in ok]); lnS=np.log(np.array([s for (l,s) in ok]))
    X=np.vstack([np.ones_like(lam),-lam**1.5]).T
    coef,_,_,_=np.linalg.lstsq(X,lnS,rcond=None)
    bp=None
    for p in np.arange(0.8,2.21,0.05):
        Xp=np.vstack([np.ones_like(lam),-lam**p]).T
        cf,_,_,_=np.linalg.lstsq(Xp,lnS,rcond=None)
        sse=float(np.sum((lnS-Xp@cf)**2))
        if bp is None or sse<bp[0]: bp=(sse,float(p),float(cf[1]))
    K=QuadraticField(SQFREE[D])
    R=float(K.regulator()); h=int(K.class_number())
    results[int(D)]={"rows":rows,"c15":float(coef[1]),"a15":float(coef[0]),
                "bestp":bp[1],"bestc":bp[2],"R":R,"h":h}
    print("D=%3d  c(p=1.5)=%.4f  best p=%.2f c=%.3f  R=%.4f h=%d  [%d pts]"
          % (D,coef[1],bp[1],bp[2],R,h,len(ok)), flush=True)
json.dump({str(k):v for k,v in results.items()}, open(os.path.join(OUT,"044_field_scan.json"),"w"))
print("\nCORRELATION CANDIDATES (c at fixed p=3/2):")
ds=sorted(results); c=np.array([results[d]["c15"] for d in ds])
R=np.array([results[d]["R"] for d in ds]); D=np.array(ds,dtype=float)
for name,xv in [("log D",np.log(D)),("R (regulator)",R),("1/R",1/R),("log D/R",np.log(D)/R)]:
    r=np.corrcoef(xv,c)[0,1]
    print("  corr(c, %-14s) = %+.3f" % (name,r))
print("golden check: c(5) = %.4f (042 ref 2.9904)" % results[5]["c15"])
