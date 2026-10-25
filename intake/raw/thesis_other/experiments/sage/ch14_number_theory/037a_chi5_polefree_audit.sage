#!/usr/bin/env sage
# 037a: THE POLE-FREE SECTOR AT IDENTITY GRADE (the Q(sqrt5) attack, part 1).
# chi5 (even real character mod 5, the golden field's character): NO pole.
# Validated 028 conventions: A_chi(f,f) = -primes_chi - [W_R - log5*F(0)],
# i.e. in operator form  A_chi = log5*G - T_P^chi - A8_classical:
# the positive term is the CONDUCTOR log5 * IDENTITY (full rank!) vs zeta's
# rank-2 pole pair. Inert primes (chi=-1: 2,3,7,13,...) enter the prime side
# NEGATIVELY at odd powers -> they ADD to A_chi. The golden-undecomposable
# channels help positivity. MEASURE: margins of A_chi per window (the true
# pole-free margin law, replacing 028's engine-floor numbers), the soft
# mode's inert/split budget, the conductor share.
# VALIDATION: entrywise vs the chi5 zero-side Gram (lcalc oracle).
import numpy as np, json, os
OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma); KTRIG = 12; NM = 2*KTRIG+1
GLN, GLW = np.polynomial.legendre.leggauss(12)
chi5 = [c for c in DirichletGroup(5) if c.order() == 2][0]
from sage.libs.lcalc.lcalc_Lfunction import Lfunction_from_character
ZC = os.path.join(OUT, "chi5_zeros_cache.json")
if os.path.exists(ZC):
    zchi = json.load(open(ZC))
else:
    print("fetching 300 chi5 zeros (lcalc)...", flush=True)
    zchi = [float(z) for z in Lfunction_from_character(chi5).find_zeros_via_N(300)]
    json.dump(zchi, open(ZC,"w"))
zchi = np.array(zchi)
print("chi5 zeros: %d, first %.4f, reach %.1f" % (len(zchi), zchi[0], zchi[-1]))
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
print("\nPOLE-FREE margins (chi5), identity-checked per window:\n")
res=[]
for lam2 in [2.5, 4.5, 9.5, 16, 36, 100]:
    ell=float(np.log(np.sqrt(float(lam2)))); NG=24001
    y=np.linspace(-ell,ell,NG); dy=y[1]-y[0]
    Mg=modes_on(y,ell)*np.exp(0.5*np.linspace(-ell,ell,NG))[None,:]
    wtr=np.full(NG,dy); wtr[0]=wtr[-1]=dy/2
    G=(Mg*wtr)@Mg.T; G=(G+G.T)/2
    NF=int(2**np.ceil(np.log2(2*NG))); FT=np.fft.rfft(Mg,NF)
    CORR=np.empty((NM,NM,NG)); upos=np.arange(NG)*dy
    for i in range(NM):
        cc=np.fft.irfft(np.conj(FT[i])[None,:]*FT,NF,axis=1)*dy; CORR[i]=cc[:,:NG]
    from scipy.interpolate import CubicSpline
    spl=[[CubicSpline(upos,CORR[i,j]) for j in range(NM)] for i in range(NM)]
    MPs=np.zeros((NM,NM)); MPi=np.zeros((NM,NM))   # split vs inert parts
    for (p,m,n,ln) in ppow(lam2*(1-1e-12)):
        u=np.log(n)
        if u>=2*ell-1e-14 or p==5: continue
        Cu=np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
        w=ln*(n**-0.5)*(Cu+Cu.T)
        cv=float(kronecker_symbol(p,5))**m
        if cv>0: MPs+=w
        else:    MPi+=w     # chi=-1 channel magnitude (enters prime side as -MPi)
    MPchi = MPs - MPi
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
    A = np.log(5.0)*G - MPchi - MA
    # zero-side Gram identity (chi5 zeros)
    Agram=np.zeros((NM,NM)); quiet=0; scaleA=max(1.0,np.max(np.abs(A)))
    for k in range(len(zchi)):
        Vk=V_at(zchi[k],ell); Tk=2.0*np.real(np.outer(np.conj(Vk),Vk))
        Agram+=Tk
        quiet=quiet+1 if np.max(np.abs(Tk))<1e-13*scaleA else 0
        if quiet>=8: break
    dev=np.max(np.abs(A-Agram))
    Lc=np.linalg.inv(np.linalg.cholesky(G)); H=Lc@A@Lc.T; H=(H+H.T)/2
    ev,evec=np.linalg.eigh(H)
    a=Lc.T@evec[:,0]
    # soft-mode budget: conductor / split / inert / arch shares
    cshare=np.log(5.0); ssh=float(a@MPs@a); ish=float(a@MPi@a); ash=float(a@MA@a)
    res.append((lam2,ev[0]))
    print("lam2=%6.1f  id=%.0e | bottom(A_chi)=%+.4e  next=%+.3e" % (lam2,dev,ev[0],ev[1]))
    print("            soft-mode budget: conductor=%.4f  split=%+.4f  inert(+)=%+.4f  arch=%+.4f"
          % (cshare, ssh, ish, ash))
    assert dev < 5e-6*scaleA, (lam2, dev)
print("\nLAW: bottom(A_chi) vs lambda (pole-free sector, identity grade):")
L=np.array([np.log(np.sqrt(r[0])) for r in res]); Mv=np.array([r[1] for r in res])
if np.all(Mv>1e-13):
    s=np.polyfit(L,np.log(Mv),1)[0]
    print("  ln(margin) slope vs L: %.3f   (margins: %s)" % (s, ", ".join("%.2e"%v for v in Mv)))
else:
    print("  margins hit noise floor: %s" % ", ".join("%.2e"%v for v in Mv))
