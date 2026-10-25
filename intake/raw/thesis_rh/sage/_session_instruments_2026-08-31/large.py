import numpy as np
from scipy.special import digamma
from scipy.optimize import brentq
from sympy import primerange
LOGPI=np.log(np.pi)
def k(t): return np.real(digamma(0.25+1j*np.asarray(t,dtype=float)/2))-LOGPI
tau0=brentq(lambda t: float(k(t)), 5.0, 8.0)
trap=getattr(np,'trapezoid',None) or np.trapz
def st(y):
    y=np.asarray(y,dtype=float); out=np.zeros_like(y); m=(y>0)&(y<1); yy=y[m]
    out[m]=np.exp(-1/yy)/(np.exp(-1/yy)+np.exp(-1/(1-yy))); out[y>=1]=1.0
    return out
def vm(N):
    lam=np.zeros(N+1)
    for p in primerange(2,N+1):
        q=p
        while q<=N:
            lam[q]=np.log(p); q*=p
    return lam
def run(L,n):
    delta=min(L/4,0.15); rIn=L/2-delta; rOut=L/2
    x,wq=np.polynomial.legendre.leggauss(n)
    W=x*rOut; WQ=wq*rOut
    d=np.abs(W); beta=np.where(d<=rIn,1.0,st((rOut-d)/(rOut-rIn)))
    gv=np.cosh(W/2)*beta; gw=gv*WQ
    M0=np.sum(WQ*np.cosh(W/2)**2*beta)
    def ghat(t):
        t=np.atleast_1d(np.asarray(t,float)); out=np.empty_like(t)
        for i in range(0,len(t),5000):
            out[i:i+5000]=(np.cos(np.outer(t[i:i+5000],W))*gw).sum(axis=1)
        return out
    tn=np.linspace(1e-10,tau0,60001)
    near=trap(ghat(tn)**2*k(tn),tn)/np.pi
    # comb via same Gauss nodes: A(t)=int g(w)g(w+t)dw, use fine uniform grid
    X=np.exp(L); N=int(np.floor(X)); lam=vm(N)
    m=8001
    ww=np.linspace(-rOut,rOut,m)
    dd=np.abs(ww); bb=np.where(dd<=rIn,1.0,st((rOut-dd)/(rOut-rIn)))
    gg=np.cosh(ww/2)*bb
    def gf(u):
        u=np.asarray(u,float); dd=np.abs(u)
        bb=np.where(dd>=rOut,0.0,np.where(dd<=rIn,1.0,st((rOut-dd)/(rOut-rIn))))
        return np.cosh(u/2)*bb
    comb=0.0
    for nn in range(2,N+1):
        if lam[nn]==0: continue
        t=np.log(nn)
        comb+=lam[nn]/np.sqrt(nn)*trap(gg*gf(ww+t),ww)
    return 2*M0**2, near, comb, 2*M0**2+near-2*comb
for L in [6.5,7.0,7.5,8.0]:
    for n in [1600]:
        p,near,comb,marg=run(L,n)
        print("L=%-5s n=%-5d 2M0^2=%+.7f near=%+.7f comb=%+.7f  MARGIN=%+.7f"%(L,n,p,near,comb,marg))
