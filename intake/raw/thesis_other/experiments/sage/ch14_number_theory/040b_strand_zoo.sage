#!/usr/bin/env sage
# 040b: STRAND ZOO — local-Euler / Liouville / doublet assignments.
# Derived from 040; see header there. The multiplicative square over the golden
# alphabet with COLOR STRANDS. Q g = SUM_n w_n (1_{W_n} g - 1_{W_n} S_n g)
# tensor e_{c(n)}; Q^dag Q computed exactly on the grid for three color
# assignments of the SAME channels (K-alphabet, Lambda_K weights,
# w_n = sqrt(Lambda_K(n)) n^{-1/4}):
#   ADDITIVE : c(n) = n (each channel its own strand; no cross terms; 033)
#   BRAID 6pi: c(n) = Omega(n) mod 3 (three strands = 3 colors x 2pi;
#              cross terms survive only between equal flip-count mod 3)
#   COHERENT : c(n) = 0 (one strand; all cross terms)
# R(c) = A_K - Q^dag Q. MEASURE bottom(R) per window per assignment:
# if braiding lifts the bottom vs additive, the 6pi structure IS part of
# the multiplicative refund. A_K identity-grade from 037b conventions.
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
print("BRAID TEST (receipt 040): bottom(A_K - QdagQ) by color assignment\n")
print("%8s %4s | %11s %11s %11s %11s %11s %11s" % ("lam2","#ch","ADD","LIOUV","PSTR","PLIOU","BLIOU","DOUB"))
for lam2 in [4.5, 9.5, 16, 36, 100]:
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
    # A_K (037b conventions)
    MPK=np.zeros((NM,NM)); chans=[]
    for (p,m,n,ln) in ppow(lam2*(1-1e-12)):
        u=np.log(n)
        if u>=2*ell-1e-14: continue
        lamK=chK(p,m)*ln
        if lamK==0.0: continue
        Cu=np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
        MPK+=lamK*(n**-0.5)*(Cu+Cu.T)
        chans.append((n,u,lamK,m,p))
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
    # channel grid actions: (1_{W_n} - T_n) g_i precomputed per channel
    acts=[]
    for (n,u,lamK,m,p) in chans:
        mask=(y<=ell-u).astype(float)
        sh=np.array([np.interp(y+u,y,Mg[i],left=0.0,right=0.0) for i in range(NM)])
        w=np.sqrt(lamK)*(n**-0.25)
        acts.append((w*(mask[None,:]*(Mg-sh)), p, m))
    Lc=np.linalg.inv(np.linalg.cholesky(G))
    def bot(R):
        H=Lc@R@Lc.T; return np.linalg.eigvalsh((H+H.T)/2)[0]
    res={}
    for name,cfun,sfun in [("ADD",  lambda k,p,m:k,    lambda m:1.0),
                           ("LIOUV",lambda k,p,m:0,    lambda m:(-1.0)**m),
                           ("PSTR", lambda k,p,m:p,    lambda m:1.0),
                           ("PLIOU",lambda k,p,m:p,    lambda m:(-1.0)**m),
                           ("BLIOU",lambda k,p,m:m%3,  lambda m:(-1.0)**m),
                           ("DOUB", lambda k,p,m:m%2,  lambda m:1.0)]:
        groups={}
        for k,(Ai,p,m) in enumerate(acts): groups.setdefault(cfun(k,p,m),[]).append(sfun(m)*Ai)
        QQ=np.zeros((NM,NM))
        for g in groups.values():
            Og=sum(g)
            QQ+=(Og*wtr)@Og.T
        QQ=(QQ+QQ.T)/2
        res[name]=bot(AK-QQ)
    print("%8.1f %4d | %+11.3e %+11.3e %+11.3e %+11.3e %+11.3e %+11.3e" %
          (lam2,len(chans),res["ADD"],res["LIOUV"],res["PSTR"],res["PLIOU"],res["BLIOU"],res["DOUB"]))
print("""
READING: BRAID > ADD at a window => the 6pi color strands genuinely refund
cross-channel overdraft; COH shows the unstructured-coherence extreme.""")
