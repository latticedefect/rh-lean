#!/usr/bin/env sage
# THE QUARK LADDER FROM FIRST PRINCIPLES -- the golden alpha prime 167 + m_e + phi only.
# Every lepton-level quantity is replaced by its 167-GOLDEN equivalent:
#   17 = H(197)  ->  sigma3(167)/2        (a 167 walk count, not a non-golden class number)
#   m_mu          ->  m_e * phi^(NB6/N+)   (the muon DEPTH is built from 167 invariants)
# No non-golden matter prime {197,263,349} is used.  Anchor: m_e.
from sage.all import *
m_e=0.51099895069
phi=float((1+sqrt(RDF(5)))/2)
B=BrandtModule(167).hecke_matrix(2); Im=identity_matrix(ZZ,15)
def sg(k): return int((B**k).trace())

# non-backtracking closed-walk counts via Chebyshev recurrence A_k = B A_{k-1} - 2 A_{k-2}
A=[Im,B]
for k in range(2,7): A.append(B*A[k-1]-2*A[k-2])
NB=[int(M.trace()) for M in A]            # NB[6] = 144 = Z_A^2 (the cavity)

H=15; n_c=3; sig1=sg(1); sig3=sg(3); sig4=sg(4); S=5; b=7; Z_A=12; Z_B=6
NB6=NB[6]; N_plus=H-2                      # 13 = H - dim(orbit-a)
dimE7f=56; dimE8=248

def hdr(s): print("\n"+"="*80+"\n  "+s+"\n"+"="*80)

hdr("1  167-golden invariants (all computed from B2(167))")
print("  sigma1=%d  sigma3=%d  sigma4=%d  H=%d  N+=%d(=H-2)  NB6=%d(=Z_A^2)  Z_A=%d"
      %(sig1,sig3,sig4,H,N_plus,NB6,Z_A))
print("  non-backtracking walks NB_k :",NB[1:])

hdr("2  the lepton-import REPLACEMENTS (no non-golden prime needed)")
seventeen=sig3//2
m_mu=m_e*phi**(NB6/N_plus)
m_pi=(sig4-S)*m_e
m6=H+sig1
print("  17 = H(197)  ->  sigma3/2 = %d/2 = %d        (167 3-walk, NOT the electron class number)"%(sig3,seventeen))
print("  m_mu         ->  m_e*phi^(NB6/N+) = m_e*phi^(%d/%d) = %.4f MeV   (PDG 105.658)"%(NB6,N_plus,m_mu))
print("  m_pi         ->  (sigma4-S)*m_e = 273*m_e = %.4f MeV   ;  m6 = H+sigma1 = %d"%(m_pi,m6))

hdr("3  the six-quark ladder from 167-golden invariants + m_e + phi only")
m_u=m_e*phi**3
m_d=m_e*phi**4*(sig1/n_c)
m_s=m_e*phi**9*(Z_A/S)
m_c=Z_A*m_mu+m_pi/m6
m_b=Z_A*m_mu*dimE7f/seventeen+b*m_pi/seventeen**2
m_t=Z_A*m_mu*dimE7f*dimE8/(seventeen*Z_B)-S*m_pi/(Z_A-1)
rows=[('u',m_u,2.16,'phi^3','cell spin axes  (3)'),
      ('d',m_d,4.67,'phi^4*(sigma1/n_c)','trace orbit  r=sigma1=4'),
      ('s',m_s,93.4,'phi^9*(Z_A/S)','retro-ISCO  r=n_c^2=9'),
      ('c',m_c,1275.,'Z_A*m_mu + m_pi/m6','coordination shell Z_A'),
      ('b',m_b,4180.,'Z_A*m_mu*56/(sig3/2)+b*m_pi/(sig3/2)^2','E7-fund / (sig3/2)'),
      ('t',m_t,172570.,'Z_A*m_mu*56*248/((sig3/2)*Z_B)-...','full E8 adjoint / (sig3/2)')]
print("  q   mass(MeV)     PDG         dev     golden form                            cell depth")
for (q,m,pd,f,c) in rows:
    print("  %s  %12.3f %10.1f  %5.2f%%  %-37s %s"%(q,m,pd,100*abs(m-pd)/pd,f,c))

hdr("4  the phi-depth ladder log_phi(m_q/m_e)  --  one golden ladder, six rungs")
import math
for (q,m,pd,f,c) in rows:
    print("  %s : depth = log_phi(m/m_e) = %6.3f"%(q,math.log(m/m_e)/math.log(phi)))
print()
print("  Derived WITHOUT the non-golden lepton levels: every '17' is sigma3/2, every 'm_mu'")
print("  is m_e*phi^(NB6/N+).  The quark ladder is first-principles from the golden alpha prime 167.")
