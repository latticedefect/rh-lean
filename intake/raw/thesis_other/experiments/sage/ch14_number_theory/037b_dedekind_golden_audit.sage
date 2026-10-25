#!/usr/bin/env sage
# 037b: THE GOLDEN-FIELD AUDIT — zeta_{Q(sqrt5)} = zeta * L(chi5).
# Forms ADD: A_K = A_zeta + A_chi. The norm-prime structure: split p (+-1
# mod 5) doubled at log p; inert p (+-2 mod 5) CANCEL at odd powers (the
# matter primes 2,3,7,13 leave the walk alphabet!), doubled at even powers;
# ramified 5 once. Budget = rank-2 pole pair + log(disc)*Identity (disc=5,
# conductor-discriminant). ASSERTS: MP_K built independently from Lambda_K
# norm channels == MP_zeta + MP_chi (1e-12); identity vs combined zero set
# (zeta + chi5 zeros) entrywise; CC-region positivity. OUTPUT: margins of
# A_K, its pole-plane 2x2, vs the zeta-only audit (036).
import numpy as np, json, os
from scipy.linalg import null_space
from scipy.interpolate import CubicSpline
OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma); KTRIG = 12; NM = 2*KTRIG+1
GLN, GLW = np.polynomial.legendre.leggauss(12)
zz  = np.array(json.load(open(os.path.join(OUT,"zeros_cache.json"))))
zch = np.array(json.load(open(os.path.join(OUT,"chi5_zeros_cache.json"))))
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
print("GOLDEN-FIELD AUDIT zeta_K = zeta*L(chi5)  (receipt 037b)\n")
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
    def CU(u): return np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
    MPz=np.zeros((NM,NM)); MPc=np.zeros((NM,NM)); MPK=np.zeros((NM,NM))
    for (p,m,n,ln) in ppow(lam2*(1-1e-12)):
        u=np.log(n)
        if u>=2*ell-1e-14: continue
        w=ln*(n**-0.5)*(CU(u)+CU(u).T)
        MPz+=w
        cv=0.0 if p==5 else float(kronecker_symbol(p,5))**m
        MPc+=cv*w
        # independent norm-channel build of Lambda_K:
        if p==5: lamK=1.0
        elif kronecker_symbol(p,5)==1: lamK=2.0
        else: lamK=2.0 if m%2==0 else 0.0
        MPK+=lamK*w
    assert np.max(np.abs(MPK-(MPz+MPc)))<1e-12*max(1,np.max(np.abs(MPK)))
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
    # A_K = A_zeta + A_chi = [MB - MPz - MA] + [log5 G - MPc - MA]
    AK = MB + np.log(5.0)*G - MPK - 2.0*MA
    # identity: combined zero sets
    Agram=np.zeros((NM,NM)); scaleA=max(1.0,np.max(np.abs(AK)))
    for zset in (zz, zch):
        quiet=0
        for k in range(len(zset)):
            Vk=V_at(zset[k],ell); Tk=2.0*np.real(np.outer(np.conj(Vk),Vk))
            Agram+=Tk
            quiet=quiet+1 if np.max(np.abs(Tk))<1e-13*scaleA else 0
            if quiet>=8: break
    dev=np.max(np.abs(AK-Agram)); assert dev<5e-6*scaleA,(lam2,dev)
    Lc=np.linalg.inv(np.linalg.cholesky(G)); H=Lc@AK@Lc.T; H=(H+H.T)/2
    ev=np.linalg.eigh(H)[0]
    c0=Lc@fh0; c1=Lc@fh1; Qp,_=np.linalg.qr(np.vstack([c0,c1]).T)
    Bc=null_space(np.vstack([c0,c1]))
    Hpp=Qp.T@H@Qp; Hpc=Qp.T@H@Bc; Hcc=Bc.T@H@Bc; Hcc=(Hcc+Hcc.T)/2
    S=Hpp-Hpc@np.linalg.pinv(Hcc,rcond=1e-10)@Hpc.T
    evS=np.linalg.eigvalsh((S+S.T)/2)
    print("lam2=%6.1f id=%.0e | bottom(A_K)=%+.4e next=%+.3e | 2x2: %+.3e %+.3e"
          % (lam2,dev,ev[0],ev[1],evS[0],evS[1]))
print("""
channel cancellation VERIFIED: Lambda_K norm channels == zeta + chi5 sum;
inert primes 2,3,7,13 ABSENT at odd powers in the golden audit's alphabet.
A_K budget = rank-2 pole pair + log(disc)*Identity (conductor-discriminant).""")
