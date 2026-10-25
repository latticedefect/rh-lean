# =============================================================================
# 41_bridge_allell_TEST_new_primes.sage  --  TEST the all-ℓ closure (receipt 40 PROOF) at NEW primes.
#   The proof (Walling 1993 Eichler Commutation Relation, all ℓ∤167) predicts the Sym²(F) transport
#   intertwines T_ℓ^(4) at EVERY prime. Receipts 13/14 verified ℓ=3,5,7,11,13. This is the genuine test:
#   run the FULL construction (3 gates + the d=2 weight-4 intertwining) at ℓ=17,19,23 (NOT previously tested),
#   with ℓ=13 as a control. Residual 0 at the new primes = the all-ℓ closure holds out of sample.
# =============================================================================
from sage.all import BrandtModule, QuadraticForm, ZZ, QQ, vector, matrix, gcd

p = 167; PREC = 120
BM = BrandtModule(p); R = BM.right_ideals(); n = len(R)
def cmat(I): return matrix(QQ,[list(b.coefficient_tuple()) for b in I.basis()])
def tracegram(I):
    b=I.basis(); return matrix(QQ,4,4,[(b[r]*b[c].conjugate()).reduced_trace() for r in range(4) for c in range(4)])
TG=[tracegram(R[i]) for i in range(n)]
G=[(TG[i]/gcd(TG[i].list())).change_ring(ZZ) for i in range(n)]
Cinv=[cmat(R[i]).inverse() for i in range(n)]
def plain_theta(Gi,prec):
    svl=QuadraticForm(ZZ,Gi).short_vector_list_up_to_length(prec); return [QQ(len(svl[k])) for k in range(len(svl))]
def harmonic_theta(Gi,a,prec):
    svl=QuadraticForm(ZZ,Gi).short_vector_list_up_to_length(prec); Ga=Gi*a; qaa=QQ(a.dot_product(Ga)); c=[QQ(0)]*prec
    for k in range(len(svl)):
        s=QQ(0)
        for x in svl[k]:
            xv=vector(ZZ,x); s+=(Ga.dot_product(xv))**2 - qaa/4*xv.dot_product(Gi*xv)
        c[k]=s
    return c
def Tl(coeffs,l,k):
    prec=len(coeffs); out=[]
    for nn in range(prec):
        if l*nn>=prec: break
        out.append(coeffs[l*nn]+(l**(k-1)*coeffs[nn//l] if nn%l==0 else 0))
    return out
def isogeny_data(l):
    data={i:[] for i in range(n)}
    for i in range(n):
        for J in R[i].cyclic_right_subideals(l):
            for jj in range(n):
                eq=J.is_right_equivalent(R[jj],certificate=True)
                if eq[0]:
                    beta=eq[1]
                    F=matrix(QQ,[vector(QQ,(beta*w).coefficient_tuple())*Cinv[i] for w in R[jj].basis()]).transpose()
                    data[i].append((jj,F,beta.reduced_norm())); break
    return data

print("="*78)
print("  TEST of the all-ℓ bridge closure (receipt 40) at NEW primes ℓ=17,19,23  (control ℓ=13)")
print("="*78)
print("  ℓ    G1 counts=Brandt   G2 isometry   G3 d=0 Eichler   d=2 residual   EXACT   [new?]")
print("  "+"-"*74)
for l in [13, 17, 19, 23]:
    data=isogeny_data(l); m=(PREC//l)-1; Bl=BM.hecke_matrix(l)
    Bcheck=matrix(ZZ,n,n); isom=True
    for i in range(n):
        for (j,F,nb) in data[i]:
            Bcheck[i,j]+=1
            if F.transpose()*TG[i]*F != nb*TG[j]: isom=False
    th0=[plain_theta(G[i],PREC) for i in range(n)]
    gate=all(Tl(th0[i],l,2)[:m]==[sum(th0[j][nn] for (j,F,nb) in data[i]) for nn in range(m)] for i in range(n))
    worst=QQ(0)
    for a in [vector(ZZ,v) for v in ([1,0,0,0],[1,1,0,0],[0,1,1,0],[1,0,0,1])]:
        for i in range(n):
            lhs=Tl(harmonic_theta(G[i],a,PREC),l,4)[:m]; rhs=[QQ(0)]*m
            for (j,F,nb) in data[i]:
                ap=G[j].inverse()*F.transpose()*G[i]*a; hj=harmonic_theta(G[j],ap,PREC)
                for nn in range(m): rhs[nn]+=hj[nn]
            worst=max(worst,max((abs(lhs[nn]-rhs[nn]) for nn in range(m)),default=QQ(0)))
    tag = "control" if l==13 else "NEW — out of sample"
    print(f"  {l:>2}    {str(Bcheck==Bl):>5}             {str(isom):>5}        {str(gate):>5}           {str(worst):>6}        {str(worst==0):>5}   {tag}")
print("="*78)
print("  Residual 0 at the NEW primes (17,19,23) = the all-ℓ Eichler Commutation Relation (Walling 1993)")
print("  holds OUT OF SAMPLE ⇒ the bridge co-action closure (receipt 40) passes its prediction test.")
print("="*78)
