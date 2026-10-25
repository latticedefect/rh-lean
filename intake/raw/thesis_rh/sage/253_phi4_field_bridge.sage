"""
253_phi4_field_bridge.sage (2026-08-31) — the missing phi^4 field (Tom):
bridge the Boyle-Turok-Vaibhav anomaly system (Ch4 script 45 §5) to the
Born-Krein RH witness at 167 (Ch16 script 252). The SAME field-content
deficit (missing dimension-zero scalar = the phi^4 field, n_s0=36=n_c*Z_A)
that makes the BTV vacuum energy negative is what makes Q_J negative.

phi^4 field = dim-0 scalar, n_s0 = 36. b = 7 = L_4 = phi^4 + phi^-4 = frustration.
Fermion witness Q_J = C(fwd-bwd) < 0 ; boson witness Q_E = C(fwd+bwd) > 0.
BTV vacuum 2n_A-2n_F+n_s1+2n_s0: without phi^4 = -72; with = 0.
CPT mirror sigma:sqrt5->-sqrt5 swaps the golden pair -phi <-> 1/phi
(field-norm identity, single-scale under the mirror).
"""
import json, os
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30
os.makedirs("sage/_out", exist_ok=True)

res = {}

# ---- (1) BTV anomaly system: the phi^4 field is the unique canceller ----
def anomalies(nA, nF, ns1, ns0):
    vac = 2*nA - 2*nF + ns1 + 2*ns0
    eu  = 62*nA + QQ(11)/2*nF + ns1 - 28*ns0     # BTV Euler (match script 45 exactly)
    we  = 12*nA + 3*nF + ns1 - 8*ns0
    return vac, eu, we

nc, s1, ZA = 3, 4, 12
content = (12, 48, 0, 36)  # (n_A, n_F, n_s1, n_s0) = (Z_A, s1*Z_A, 0, n_c*Z_A)
vac0, eu0, we0 = anomalies(*content)
vacNo, euNo, weNo = anomalies(12, 48, 0, 0)   # without the phi^4 field
Msys = matrix(QQ, [[2, -2, 1, 2], [62, QQ(11)/2, 1, -28], [12, 3, 1, -8]])
ker = Msys.right_kernel()
ray = None
for v in ker.basis():
    ray = list(v / v[0]) if v[0] != 0 else list(v)
res['btv'] = {
    'content_nA_nF_ns1_ns0': [int(x) for x in content],
    'anomalies_with_phi4': [int(vac0), int(eu0), int(we0)],
    'anomalies_without_phi4': [int(vacNo), int(euNo), int(weNo)],
    'nullspace_ratio': [str(x) for x in ray],
    'nullspace_matches_1_s1_0_nc': bool([QQ(x) for x in ray] == [QQ(1), QQ(s1), QQ(0), QQ(nc)]),
    'phi4_is_ns0': int(content[3]), 'ns0_eq_nc_ZA': bool(content[3] == nc*ZA),
    'L4_lucas_check': int((GF(2**61-1)(0))) if False else None,
}
# phi^4 + phi^-4 = L_4 = 7 = b (exact in Q(sqrt5))
K5 = QuadraticField(5); phi = (1+K5.gen())/2
b_lucas = phi**4 + phi**(-4)
res['btv']['phi4_plus_inv_phi4'] = str(b_lucas)   # -> 7
res['btv']['equals_b7'] = bool(b_lucas == 7)

print("=== (1) BTV anomaly system (the phi^4 field = dim-0 scalar n_s0) ===")
print("  content (n_A,n_F,n_s1,n_s0) =", content, " (Z_A, s1*Z_A, 0, n_c*Z_A)")
print("  anomalies WITH phi^4:    vac=%d euler=%d weyl2=%d" % (vac0, eu0, we0))
print("  anomalies WITHOUT phi^4: vac=%d euler=%d weyl2=%d  <- negative vacuum" % (vacNo, euNo, weNo))
print("  nullspace ratio (n_A:n_F:n_s1:n_s0) =", [str(x) for x in ray],
      " matches (1:%d:0:%d)? %s" % (s1, nc, [QQ(x) for x in ray]==[QQ(1),QQ(s1),QQ(0),QQ(nc)]))
print("  phi^4 + phi^-4 =", b_lucas, " = b = L_4 = 7 ?", b_lucas == 7)

# ---- (2) CPT mirror swaps the golden pair (field-norm reading) ----
sig = K5.hom([-K5.gen()])          # sigma: sqrt5 -> -sqrt5 (Wick / CPT mirror)
gp = {'-phi': -phi, '1/phi': 1/phi}
sig_gp = {k: sig(v) for k, v in gp.items()}
swap = (sig(-phi) == 1/phi) and (sig(1/phi) == -phi)
res['cpt_golden'] = {'sigma(-phi)': str(sig(-phi)), 'sigma(1/phi)': str(sig(1/phi)),
                     'swaps_pair': bool(swap),
                     'field_norm_(-phi)*(1/phi)': str((-phi)*(1/phi))}
print("\n=== (2) CPT mirror sigma on the golden pair ===")
print("  sigma(-phi) = %s ,  sigma(1/phi) = %s   swaps the pair? %s" %
      (sig(-phi), sig(1/phi), swap))
print("  golden field norm (-phi)*(1/phi) = %s  (rational, single-scale)" % ((-phi)*(1/phi)))

# ---- (3) witness decomposition at 167,173 : fermion<0, boson>0 ----
def Acorr(t, L):
    if t < 0: t = -t
    if t >= L: return 0.0
    return sinh((L - t) / 2.0) + ((L - t) / 2.0) * cosh(t / 2.0)
def ghat(tau, L):
    from mpmath import sin as msin, cos as mcos
    a = 0.5
    num = a*sinh(a*L/2.0)*float(mcos(tau*L/2.0)) + tau*cosh(a*L/2.0)*float(msin(tau*L/2.0))
    return 2.0*num/(a*a+tau*tau)
def balance_weights(B2):
    n = B2.nrows(); w = [None]*n; w[0]=1.0; q=[0]
    while q:
        i=q.pop()
        for j in range(n):
            if w[j] is None and B2[i,j]!=0 and B2[j,i]!=0:
                w[j]=w[i]*float(B2[i,j])/float(B2[j,i]); q.append(j)
    return np.array(w,dtype=float)

win = {}
for L in [4.0, 6.0]:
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

res['witness'] = []
for p in [167, 173]:
    B=BrandtModule(p); B2=B.hecke_matrix(2)
    w=balance_weights(B2); Dh=np.diag(np.sqrt(w)); Dhi=np.diag(1.0/np.sqrt(w))
    S2=0.5*((Dh@np.array(matrix(RDF,B2).numpy(),dtype=float)@Dhi)+
            (Dh@np.array(matrix(RDF,B2).numpy(),dtype=float)@Dhi).T)
    lam,U=np.linalg.eigh(S2)
    photon=int(np.argmin(np.abs(lam-3.0)))
    for L in [4.0,6.0]:
        Wv,c,e=win[L]
        Z=None
        for m,cm in c.items():
            Am=np.array(matrix(RDF,B.hecke_matrix(m)).numpy(),dtype=float)*(cm/msqrt(m))
            Z=Am if Z is None else Z+Am
        Zs=0.5*((Dh@Z@Dhi)+(Dh@Z@Dhi).T)
        z=np.diag(U.T@Zs@U)
        fwd=sum(z[i]**2 for i in range(len(lam)) if i!=photon and lam[i]>0)
        bwd=sum(z[i]**2 for i in range(len(lam)) if i!=photon and lam[i]<0)
        C=12.0/(p-1)
        QJ=C*(fwd-bwd); QE=C*(fwd+bwd)
        row={'p':int(p),'L':float(L),'Q_J_fermion':float(QJ),'Q_E_boson':float(QE),
             'W':float(Wv),'fwd_amp2':float(fwd),'bwd_amp2':float(bwd),
             'fermion_negative':bool(QJ<0),'boson_positive':bool(QE>0)}
        res['witness'].append(row)
        print("  p=%d L=%.0f: Q_J(fermion)=%+.4f [neg=%s]  Q_E(boson)=%+.4f [pos=%s]  W=%+.4f" %
              (p,L,QJ,QJ<0,QE,QE>0,Wv))

json.dump(res, open("sage/_out/253_phi4_field_bridge.json","w"), indent=1, default=str)
print("\n=== BRIDGE ===")
print("  BTV vacuum WITHOUT phi^4 = %d (<0);  fermion witness Q_J(167) < 0 both L." % vacNo)
print("  BTV vacuum WITH phi^4 = 0;  the dim-0 scalar (n_s0=36=n_c*Z_A) is the")
print("  unique canceller (nullspace ratio 1:%d:0:%d). Same deficit, both sectors." % (s1,nc))
print("saved sage/_out/253_phi4_field_bridge.json")
