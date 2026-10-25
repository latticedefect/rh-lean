#!/usr/bin/env sage
# 042d: THE POLARIZATION DYNAMIC — parity of the 2x2's soft direction.
# The pole plane is spanned by v0=e^{-y/2}, v1=e^{+y/2}; parity y -> -y
# swaps them: even = cosh(y/2) (the s<->1-s SYMMETRIC pole combination),
# odd = sinh(y/2) (ANTIsymmetric — the doublet/chirality direction).
# Measure the even-fraction of the soft S-eigenvector vs lambda: the
# gap's polarization between the symmetric and chiral pole channels.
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
def chK(p,m):
    if p==5: return 1.0
    return 2.0 if (kronecker_symbol(p,5)==1 or m%2==0) else 0.0
def ppow(X):
    out=[]
    for p in prime_range(2,int(X)+1):
        n=p; m=1
        while n<=X: out.append((int(p),m,int(n),float(np.log(p)))); n*=p; m+=1
    return out
print("POLARIZATION OF THE GOLDEN 2x2 (receipt 042d):\n")
print("%8s | %12s | %s" % ("lam2","S_soft","even(cosh) fraction of soft direction"))
for lam2 in [2.5,4.5,7.5,9.5,12.0,16.0]:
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
    AK=np.outer(fh0,fh1)+np.outer(fh1,fh0)+np.log(5.0)*G-MPK-2.0*MA
    Lc=np.linalg.inv(np.linalg.cholesky(G)); H=Lc@AK@Lc.T; H=(H+H.T)/2
    c0=Lc@fh0; c1=Lc@fh1; Qp,_=np.linalg.qr(np.vstack([c0,c1]).T)
    Bc=null_space(np.vstack([c0,c1]))
    Hpp=Qp.T@H@Qp; Hpc=Qp.T@H@Bc; Hcc=Bc.T@H@Bc
    S=Hpp-Hpc@np.linalg.pinv((Hcc+Hcc.T)/2,rcond=1e-10)@Hpc.T
    evs,evec=np.linalg.eigh((S+S.T)/2)
    # soft direction back to coefficient space, then to function space
    wred=Qp@evec[:,0]              # reduced coords
    a=Lc.T@wred                    # raw mode coefficients
    gfun=a@Mg                      # g(y) on the grid
    ge=0.5*(gfun+gfun[::-1]); go=0.5*(gfun-gfun[::-1])
    Ee=float(np.sum(ge*ge*wtr)); Eo=float(np.sum(go*go*wtr))
    print("%8.1f | %+12.4e | even %.4f   odd %.4f" % (lam2,evs[0],Ee/(Ee+Eo),Eo/(Ee+Eo)))
print("\n(1.0 even = the symmetric cosh pole channel; 0 = the chiral sinh/doublet channel)")
