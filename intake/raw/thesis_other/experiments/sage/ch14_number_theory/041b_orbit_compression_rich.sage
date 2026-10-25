#!/usr/bin/env sage
# 041b: class-size robustness of 041 (KTRIG=24, 49 modes).
# 041: WHERE DOES THE OVERDRAFT LIVE? The deficiency-compression test.
# Connes' square is the compression to S_L (-) E*B_L — the COMPLEMENT of
# the dilation-orbit span. Poor man's version on the 25-mode class:
# span_orbit = { class-projections of g0(. + log n), n in the golden
# alphabet and reciprocals } for g0 = the bump mode. Compute the residual
# R_K = B + log5*G - 2*A8 - D_K (037c) and its bottom ON THE COMPLEMENT
# of the orbit span. If the lift is dramatic, the additive-square
# overdraft is SUPPORTED ON THE DILATION ORBIT — the compression
# mechanism seen numerically; the deficiency directions are already safe.
import numpy as np, json, os
from scipy.linalg import null_space
from scipy.interpolate import CubicSpline
OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma); KTRIG = 24; NM = 2*KTRIG+1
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
print("ORBIT-COMPRESSION TEST (receipt 041): is the overdraft ON the orbit?\n")
print("%8s %4s %6s | %12s %14s %s" % ("lam2","#ch","dimO","bot(R_K)","bot(R_K|perp)","lift"))
for lam2 in [36, 100]:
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
    DK=np.zeros((NM,NM)); chans=[]
    for (p,m,n,ln) in ppow(lam2*(1-1e-12)):
        u=np.log(n)
        if u>=2*ell-1e-14: continue
        lamK=chK(p,m)*ln
        if lamK==0.0: continue
        chans.append((n,u))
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
    RK=np.outer(fh0,fh1)+np.outer(fh1,fh0)+np.log(5.0)*G-2.0*MA-DK
    Lc=np.linalg.inv(np.linalg.cholesky(G)); H=Lc@RK@Lc.T; H=(H+H.T)/2
    botR=np.linalg.eigvalsh(H)[0]
    # dilation-orbit span of the bump mode g0 (class projections, reduced coords)
    g0=Mg[0]
    ovecs=[]
    for (n,u) in chans:
        for s in (+1.0,-1.0):
            shifted=np.interp(y+s*u, y, g0, left=0.0, right=0.0)
            b=(Mg*wtr)@shifted                  # <g_i, U g0>
            a=np.linalg.solve(G,b)              # class projection coeffs
            ovecs.append(Lc.T.T@... if False else (np.linalg.inv(Lc.T)@a))
    # reduced-coord representation: vector w with a = Lc^T w  => w = (Lc^T)^{-1} a
    O=np.array(ovecs).T                          # NM x dimO
    Qo,Ro=np.linalg.qr(O)
    keep=np.abs(np.diag(Ro))>1e-8*np.max(np.abs(np.diag(Ro)))
    Qo=Qo[:,keep]; dimO=Qo.shape[1]
    C=null_space(Qo.T)                           # complement basis
    botPerp=np.linalg.eigvalsh(C.T@H@C)[0]
    print("%8.1f %4d %6d | %+12.4e %+14.4e | x%.1f" %
          (lam2,len(chans),dimO,botR,botPerp,abs(botR/botPerp) if botPerp!=0 else float('inf')))
print("""
READING: bot(R_K|perp) >> bot(R_K) (toward 0) => the overdraft is carried
by the dilation orbit of the vacuum mode — the deficiency complement is
where positivity already lives = Connes' compression mechanism, visible.""")
