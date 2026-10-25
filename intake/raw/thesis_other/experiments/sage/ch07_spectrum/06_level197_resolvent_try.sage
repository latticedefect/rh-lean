#!/usr/bin/env sage
# Try the α-style descending resolvent (Σ σ_k/β^k) at the ELECTRON level 197.
# α⁻¹ = 137 + Σσ_k(167)/137^k + δ  (forced walk-count resolvent). Does the
# analogous σ_k(197) resolvent give a lepton correction / electron structure?
RF=RealField(120); phi=(1+RF(5).sqrt())/2; lnphi=phi.log()
B=BrandtModule(197).hecke_matrix(2)
sk=[ZZ((B^k).trace()) for k in range(1,9)]
print("σ_k(197) = Tr(B_197^k) =", sk)
# NB_k (non-backtracking) via Chebyshev p_k = λ p_{k-1} - 2 p_{k-2} on eigenvalues
eigs=[RF(r) for r in B.change_ring(RDF).eigenvalues()]
def NB(k):
    tot=RF(0)
    for lam in eigs:
        p0,p1=RF(1),RF(lam)
        if k==0: tot+=p0; continue
        if k==1: tot+=p1; continue
        for _ in range(2,k+1): p0,p1=p1,RF(lam)*p1-2*p0
        tot+=p1
    return tot
print("NB_6(197) =", float(NB(6)), "  NB_6(167)=144 for comparison")
# resolvent Σ σ_k/β^k at β=137 and β=197
for beta in (137,197):
    R=sum(RF(sk[k-1])/RF(beta)**k for k in range(1,9))
    print("Σσ_k(197)/%d^k = %.8f"%(beta,float(R)))
# the lepton corrections to compare against
m_e=RF('0.51099895'); 
for L,mpdg,bb in [('muon',RF('105.6583755'),RF(144)/13),('tau',RF('1776.86'),RF(305)/18)]:
    D=mpdg.log()/lnphi/RF(1) ; D=(mpdg/m_e).log()/lnphi - bb
    print("%s correction Δ = %.8f"%(L,float(D)))
