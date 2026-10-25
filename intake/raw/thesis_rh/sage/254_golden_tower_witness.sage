"""
254_golden_tower_witness.sage (2026-08-31) — the matrix+weights Born-Krein
witness Q_J on the GOLDEN-prime tower (Tom: "we were so close... go fix this").
Machinery identical to 231/252. Golden primes = orbit-a pair a_2=+-phi present.
Q_J = 12(Tr(J Z^2)-e^2)/(p-1), J=sgn(S2), S2=D^{1/2}B(2)D^{-1/2} sym,
Z=sum_m (c_m/sqrt m) B(m), c_m=Lambda(m)(1+1/m)/2. Compare to generic tower.
Does Q_J -> W cleanly up the golden tower?
"""
import json, os
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30
os.makedirs("sage/_out", exist_ok=True)

GOLDEN = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499, 677, 1061, 1319]

def Acorr(t, L):
    if t < 0: t = -t
    if t >= L: return 0.0
    return sinh((L-t)/2.0) + ((L-t)/2.0)*cosh(t/2.0)
def ghat(tau, L):
    from mpmath import sin as msin, cos as mcos
    a=0.5
    num=a*sinh(a*L/2.0)*float(mcos(tau*L/2.0))+tau*cosh(a*L/2.0)*float(msin(tau*L/2.0))
    return 2.0*num/(a*a+tau*tau)
def balance_weights(B2):
    n=B2.nrows(); w=[None]*n; w[0]=1.0; q=[0]
    while q:
        i=q.pop()
        for j in range(n):
            if w[j] is None and B2[i,j]!=0 and B2[j,i]!=0:
                w[j]=w[i]*float(B2[i,j])/float(B2[j,i]); q.append(j)
    assert all(v is not None for v in w),"disconnected"
    return np.array(w,dtype=float)

# window analytics (p-independent), identical to 231/252
win={}
for L in [4.0,6.0]:
    X=exp(L); M0=L/2.0+sinh(L/2.0)
    def integ(tau):
        tt=float(tau); k=float(digamma(mpc(0.25,tt/2.0)).real)-mlog(mpi)
        return ghat(tt,L)**2*k
    arch=float(mpquad(integ,[0,2,5,20,100,1000,10000,100000]))/mpi
    P=2.0*M0*M0+arch
    comb=0.0; n=2
    while n<=X:
        f=factor(n)
        if len(f)==1: comb+=float(mlog(int(f[0][0])))*Acorr(mlog(n),L)/msqrt(n)
        n+=1
    Wv=P-2.0*comb
    sup=[(int(nn),float(mlog(int(factor(nn)[0][0])))) for nn in range(2,int(exp(L/2.0))+1) if len(factor(nn))==1]
    c={m:lam*(1.0+1.0/m)/2.0 for m,lam in sup}
    e=sum(cm/msqrt(m)*float(sigma(m,1)) for m,cm in c.items())
    win[L]=(Wv,c,e)
    print("L=%.0f W=%.6f e=%.4f"%(L,Wv,e),flush=True)

res={"golden":[int(p) for p in GOLDEN],"cells":[]}
OUT="sage/_out/254_golden_tower_witness.json"
for p in GOLDEN:
    B=BrandtModule(p); dim=int(B.dimension()); B2=B.hecke_matrix(2)
    w=balance_weights(B2); Dh=np.diag(np.sqrt(w)); Dhi=np.diag(1.0/np.sqrt(w))
    A2=np.array(matrix(RDF,B2).numpy(),dtype=float)
    S2=0.5*((Dh@A2@Dhi)+(Dh@A2@Dhi).T)
    lam,U=np.linalg.eigh(S2)
    npos=int(np.sum(lam>1e-9)); nneg=int(np.sum(lam<-1e-9))
    photon=int(np.argmin(np.abs(lam-3.0)))
    J=U@np.diag(np.sign(lam))@U.T
    for L in [4.0,6.0]:
        Wv,c,e=win[L]
        Z=None
        for m,cm in c.items():
            Am=np.array(matrix(RDF,B.hecke_matrix(m)).numpy(),dtype=float)*(cm/msqrt(m))
            Z=Am if Z is None else Z+Am
        Zs=0.5*((Dh@Z@Dhi)+(Dh@Z@Dhi).T)
        Z2=Zs@Zs
        QJ=12.0*(float(np.trace(J@Z2))-e*e)/(p-1)
        QE=12.0*(float(np.trace(Z2))-e*e)/(p-1)
        rel=abs(QJ-Wv)/abs(Wv) if Wv else float('nan')
        cell={"p":int(p),"L":float(L),"dim":dim,"npos":npos,"nneg":nneg,
              "Q_J":float(QJ),"Q_E":float(QE),"W":float(Wv),
              "QJ_minus_W":float(QJ-Wv),"rel":float(rel)}
        res["cells"].append(cell)
        json.dump(res,open(OUT,"w"),indent=1)
        print("p=%5d L=%.0f dim=%3d (%d,%d) Q_J=%+8.4f W=%+7.4f QJ-W=%+8.4f rel=%.3f"%
              (p,L,dim,npos,nneg,QJ,Wv,QJ-Wv,rel),flush=True)

print("\n=== golden tower convergence, L=6 (Q_J -> W?) ===")
for c in res["cells"]:
    if c["L"]==6.0:
        print("  p=%5d: Q_J=%+8.4f  W=%+7.4f  QJ-W=%+8.4f  rel=%.3f"%(c["p"],c["Q_J"],c["W"],c["QJ_minus_W"],c["rel"]))
print("=== golden tower convergence, L=4 ===")
for c in res["cells"]:
    if c["L"]==4.0:
        print("  p=%5d: Q_J=%+8.4f  W=%+7.4f  QJ-W=%+8.4f  rel=%.3f"%(c["p"],c["Q_J"],c["W"],c["QJ_minus_W"],c["rel"]))
print("saved",OUT)
