import numpy as np
from scipy.special import digamma
from scipy.optimize import brentq
LOGPI=np.log(np.pi)
def k(t): return np.real(digamma(0.25+1j*np.asarray(t,dtype=float)/2))-LOGPI
tau0=brentq(lambda t: float(k(t)), 5.0, 8.0)
trap = getattr(np,'trapezoid',None) or np.trapz
def st(y):
    y=np.asarray(y,dtype=float); out=np.zeros_like(y)
    m=(y>0)&(y<1); yy=y[m]
    out[m]=np.exp(-1/yy)/(np.exp(-1/yy)+np.exp(-1/(1-yy)))
    out[y>=1]=1.0
    return out
def setup(L,n=800):
    delta=min(L/4,0.15); rIn=L/2-delta; rOut=L/2
    x,wq=np.polynomial.legendre.leggauss(n)
    W=x*rOut; WQ=wq*rOut
    d=np.abs(W); beta=np.where(d<=rIn,1.0,st((rOut-d)/(rOut-rIn)))
    g=np.cosh(W/2)*beta
    M0=np.sum(WQ*np.cosh(W/2)**2*beta); B=np.sum(WQ*g)
    gw=g*WQ
    def ghat(t):
        t=np.atleast_1d(np.asarray(t,dtype=float))
        out=np.empty_like(t)
        step=20000
        for i in range(0,len(t),step):
            out[i:i+step]=(np.cos(np.outer(t[i:i+step],W))*gw).sum(axis=1)
        return out
    return B,M0,ghat,rOut
for L in [0.02,0.05,0.1,0.2,0.3,0.4,0.5,0.6,0.65,0.6931]:
    B,M0,ghat,rOut=setup(L)
    tn=np.linspace(1e-9,tau0,4001)
    near=trap(ghat(tn)**2*k(tn),tn)/np.pi
    T=max(300.0,300.0/L)
    tf=np.linspace(tau0,T,200001)
    far=trap(ghat(tf)**2*k(tf),tf)/np.pi
    tot=2*M0**2+near+far
    print("L=%-7s B=%.5f M0=%.5f 2M0^2=%+.5e near=%+.5e far=%+.5e TOTAL=%+.5e | (2M0^2+near)/B^2=%+.4f far/B^2=%+.4f"%(L,B,M0,2*M0**2,near,far,tot,(2*M0**2+near)/B**2,far/B**2))
print("tau0=",tau0,"  C=-int_0^tau0 k =",-trap(k(np.linspace(1e-9,tau0,200001)),np.linspace(1e-9,tau0,200001)))
