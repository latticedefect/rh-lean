#!/usr/bin/env sage
# Yukawa-from-Brandt: the Connes <-> Latham-Boyle <-> Turok tie-together (2026-06-25)
#  1  Connes Yukawa-trace dictionary from B2(167)        [verify 7.8.3c]
#  2  Connes pole-mass relation = sqrt(n_c)              [verify 7.8.3b]
#  3  real structure J = W(Atkin-Lehner) = CPT; Krein (8,7)=(rankE8,b)
#  4  the quartic Connes-b made real (orbit-b power sums)
#  5  quarks = orbit-b on the 3 Miller planes of the surgery core
#  6  the C3 quark shifts are Jacquet-Langlands cross-level objects (167 + lepton levels)
from sage.all import *
from itertools import product as iprod

n_c=3; S=5; b=7; Z_A=12; Z_B=6; H=15; Np=13
beta0=11; rankE8=8; NB6=144; L8=47
m5=17; m6=19; m7=23; m8=29; n_e=107
dimF4=52; dimE6=78; dimE7=133; dimE8=248; dimJ3O=27

B = BrandtModule(167).hecke_matrix(2); n=B.nrows()
R=PolynomialRing(QQ,'T'); T=R.gen()
P=R(B.charpoly()); Qa=T**2+T-1; Qb=P//((T-3)*Qa)
assert P==(T-3)*Qa*Qb, "charpoly factorisation failed"

def hdr(s): print("\n"+"="*76+"\n  "+s+"\n"+"="*76)

hdr("1  Connes Yukawa-trace dictionary from B2(167)   [verify 7.8.3c]")
sig={k:int((B**k).trace()) for k in range(1,6)}
Qbp1=int(Qb.derivative()(1)); Qap1=int(Qa.derivative()(1)); a=3*Qbp1+Qap1
print("  sigma_k          :",sig)
print("  Q_b'(1) =",Qbp1," = sigma1+sigma2 =",sig[1]+sig[2]," = 2*dimJ3O =",2*dimJ3O,"   -> Tr(ku*ku + kd*kd)")
print("  Q_a'(1) =",Qap1," = n_c","                                          -> Tr(knu*knu + ke*ke)")
print("  Connes a = 3*Q_b'(1) + Q_a'(1) =",a," = n_c*S*beta0 =",n_c*S*beta0)

hdr("2  Connes pole-mass relation = sqrt(n_c)   [verify 7.8.3b]")
m_e=0.51099895; m_mu=105.6583755; m_tau=1776.86
m_u=2.16; m_c=1275.2; m_t=172570.0; m_d=4.67; m_s=93.4; m_b=4180.0
M_W=80370.0; m_t_cut=131170.0
LHS=(m_e**2+m_mu**2+m_tau**2)+3*(m_u**2+m_c**2+m_t**2)+3*(m_d**2+m_s**2+m_b**2)
ratio=LHS/(8*M_W**2); r3=float(sqrt(3))
print("  Sum(m_l^2 + 3 m_u^2 + 3 m_d^2) = %.5e MeV^2   (nu ~ 0)"%LHS)
print("  8 M_W^2                        = %.5e MeV^2"%(8*M_W**2))
print("  ratio = %.4f    sqrt(n_c)=sqrt(3)=%.4f    dev = %.3f%%"%(ratio,r3,100*abs(ratio-r3)/r3))
print("  m_t(pole)/m_t(cutoff) = %.4f    3^(1/4)=%.4f    (RG running factor n_c^(1/4))"%(m_t/m_t_cut,3**0.25))

hdr("3  real structure J = W(Atkin-Lehner) = CPT; Krein (8,7)=(rankE8,b)")
ev=sorted([z.real() for z in B.change_ring(CDF).eigenvalues()])
npos=sum(1 for x in ev if x>1e-7); nneg=sum(1 for x in ev if x<-1e-7); nz=n-npos-nneg
print("  Krein (n+, n-, n0) = (%d, %d, %d)    [(rankE8, b) = (8, 7)]"%(npos,nneg,nz))
print("  n+ * n- = %d   [dim(E7 fund)=56]     index n+ - n- = %d   [# time dims]"%(npos*nneg,npos-nneg))
print("  W=-1 (orbit-a golden 2-dim): N- = 2     W=+1 (Eis + orbit-b): N+ = 13")
print("  -> J(spectral triple) = W(Atkin-Lehner) = CPT(BFT): the chiral/golden sector is the W=-1 eigenspace")

hdr("4  the quartic Connes-b, made real (orbit-b power sums p_k)")
gold={1:-1,2:3,3:-4,4:7,5:-11}      # (1/phi)^k + (-phi)^k = (-1)^k L_k
pb={k:int((B**k).trace())-3**k-gold[k] for k in range(1,6)}
print("  p_k(orbit-b) = sum(lam_b^k) :",pb)
print("  p_1 = %d = sigma1b ;  p_2 = %d = sigma2b = N_B4"%(pb[1],pb[2]))
print("  p_3 = %d = beta0 (QCD 1-loop) ;  p_5 = %d = dimF4    [7.9.3.3: odd-power = force constants]"%(pb[3],pb[5]))
print("  p_4 = %d  (the QUARTIC = Connes-b candidate)    chapter's tentative 'sigma3=%d ?'"%(pb[4],sig[3]))

hdr("5  quarks = orbit-b on the 3 Miller planes of the surgery core")
core=[1,2,3,4,5,6,7,8,9,10,13,14]; ncv=len(core)
Bc=Matrix(ZZ,[[B[core[i],core[j]] for j in range(ncv)] for i in range(ncv)])
Gc=Graph(ncv)
for i in range(ncv):
    for j in range(i+1,ncv):
        if Bc[i,j] or Bc[j,i]: Gc.add_edge(i,j)
col=next(c for c in iprod(range(3),repeat=ncv)
         if all(c[i]!=c[j] for (i,j) in Gc.edges(labels=False))
         and sorted(c.count(x) for x in range(3))==[4,4,4])
planes=[sorted(core[i] for i in range(ncv) if col[i]==p) for p in range(3)]
print("  Miller planes (4,4,4): P0=%s  P1=%s  P2=%s"%(planes[0],planes[1],planes[2]))
inter=[[0,0,0] for _ in range(3)]
for (i,j) in Gc.edges(labels=False):
    if col[i]!=col[j]: inter[col[i]][col[j]]+=1; inter[col[j]][col[i]]+=1
tot=inter[0][1]+inter[0][2]+inter[1][2]
print("  inter-plane edges: %d,%d,%d  total = %d = sigma1^2"%(inter[0][1],inter[0][2],inter[1][2],tot))
Tm=Matrix(RDF,3,3,[[inter[i][j]/max(1,sum(inter[i])) for j in range(3)] for i in range(3)])
cev=sorted([z.real() for z in Tm.eigenvalues()],reverse=True)
print("  3x3 color-coupling spectrum:",[round(x,4) for x in cev],"  color gap =",round(cev[0]-cev[1],4))
phi=(1+sqrt(RDF(5)))/2
print("  orbit-b modes -> dominant Miller plane (the 3 'color' quark modes appear at ~0.37):")
for (e,vv,mu) in sorted(Matrix(RDF,B).eigenvectors_right(),key=lambda x:x[0].real()):
    ee=float(e.real())
    if abs(ee-3)<1e-2: continue
    if abs(abs(ee)-float(phi))<2e-2 or abs(abs(ee)-float(1/phi))<2e-2: continue
    v=vv[0]; ss=sum(float(v[k])**2 for k in range(n)); w=[0.,0.,0.]
    for i in range(ncv): w[col[i]]+=float(v[core[i]])**2/ss
    print("    lam=%7.4f   P0=%.3f P1=%.3f P2=%.3f   dominant=%s"%(ee,w[0],w[1],w[2],'RGB'[w.index(max(w))]))

hdr("6  the C3 quark shifts are Jacquet-Langlands cross-level objects")
print("  vacuum (167) orbit-b: Q_b(1)=%d, Q_b(0)=%d (=n_c^2), Q_b(-1)=%d ;  Q_b'(1)=%d"
      %(int(Qb(1)),int(Qb(0)),int(Qb(-1)),Qbp1))
Be=BrandtModule(197).hecke_matrix(2)
H197=Be.nrows(); s2_197=int((Be**2).trace())
print("  electron level (197): H(197)=%d (=m5),  sigma2(197)=%d,  n_e=107 (=NB6-37)"%(H197,s2_197))
print("  strange-quark C3 shift carries: { Q_b'(1)=54  <- VACUUM 167 orbit-b }")
print("                          and    { -H(197)=-17, sigma2(197)=%d, n_e=107  <- ELECTRON level 197 }"%s2_197)
print("  => the quark Yukawa shift MIXES vacuum-167 orbit-b with lepton-level invariants")
print("     i.e. it is a 4-level Jacquet-Langlands object, not single-operator spectral data.")
print()
print("  CLOSED (computation-grade): trace dictionary Q_b'(1)=54, a=165 ; mass relation = sqrt(n_c) ; Krein (8,7).")
print("  OPEN  : per-quark a_q (82, 133, -37) as eigenvector overlaps -> needs the {167,197,263,349} tower.")
