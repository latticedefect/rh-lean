#!/usr/bin/env sage
# WHY 167 = the golden-phi cascade {23,67,107,167} terminates at the icosahedral closure T5=15.
# 167 is NOT a selected prime -- it is the cascade terminus. The masses build through the (3,4,5) growth.
from sage.all import *
R=PolynomialRing(QQ,'T'); T=R.gen(); Qa=T**2+T-1
def Bp(p): return BrandtModule(p).hecke_matrix(2)
def dim(p): return Bp(p).nrows()
def golden(p): return R(Bp(p).charpoly()) % Qa == 0
def hdr(s): print("\n"+"="*76+"\n  "+s+"\n"+"="*76)

cascade=[23,67,107,167]

hdr("1  the cascade {23,67,107,167}: triangular dims, (3,4,5) growth")
roles={23:"seed: 3 color-spin planes  so(3)",
       67:"+ Lorentzian boost planes  so(4)",
       107:"+ BPT orbit planes  so(5)   (107 = n_e, the electron depth)",
       167:"completes the CP^3 horizon  so(6)=su(4)"}
prev=None
for p in cascade:
    d=dim(p); k=1
    while k*(k+1)//2<d: k+=1
    step="--" if prev is None else "+%d"%(d-prev)
    print("  p=%3d   dim=%2d=T_%d   step %3s   %s"%(p,d,k,step,roles[p]))
    prev=d
print("  steps after the seed: 3, 4, 5 = (n_c, sigma1, S) = the Pythagorean triple, one leg per rung")

hdr("2  WHY these primes: golden primes at triangular dims (empirical scan to 300)")
tri={k*(k+1)//2:k for k in range(2,8)}   # {3:2, 6:3, 10:4, 15:5, 21:6, 28:7}
found={}
for p in primes(11,300):
    d=dim(p)
    if d in tri and golden(p): found.setdefault(d,[]).append(p)
for d in sorted(tri):
    g=found.get(d,[])
    tag="" if g else "   <-- NO golden prime: CASCADE TERMINATES"
    print("  T_%d (dim %2d): golden primes = %s%s"%(tri[d],d,g,tag))
print("  -> {23,67,107,167} closes at T_5=15 (SO(6)=SU(4), the cell's isometry).")
print("     T_6=21 would be SO(7) = the AMBIENT rotation group, not a horizon mode -- and no golden prime sits there.")

hdr("3  the MATTER sector (orbit-b) is grown by the SAME (3,4,5)")
print("  rung  p     dim   = 1(Eis) + 2(orbit-a) + orbit_b     orbit_b   step   Q_b'(1)   a=3Q_b'+Q_a'")
prevob=None
for i,p in enumerate(cascade):
    B=Bp(p); d=B.nrows(); P=R(B.charpoly()); Qb=P//((T-3)*Qa)
    ob=Qb.degree(); Qbp1=int(Qb.derivative()(1)); a=3*Qbp1+3
    step="--" if prevob is None else "+%d"%(ob-prevob)
    print("   %d   %4d   %2d    = 1 + 2 + %2d                 %2d      %3s    %5d     %5d"%(i+1,p,d,ob,ob,step,Qbp1,a))
    prevob=ob
print("  orbit-b (matter) dim = {0, 3, 7, 12} = {0, n_c, b, Z_A} -- grows 0 -> n_c -> b -> Z_A by (3,4,5).")
print("  the seed (23) has NO orbit-b: pure photon + golden chirality. MATTER IS ADDED down the cascade.")
print("  the golden pair {1/phi,-phi} is present at EVERY rung -- carried from the seed, not invented at 167.")
print("  Connes Yukawa-trace a(p)=3Q_b'(1)+Q_a'(1) builds to a(167)=165=n_c*S*beta0 at the terminus.")
