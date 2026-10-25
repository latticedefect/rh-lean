# =============================================================================
# 45_fold_the_photon_attack.sage  --  ATTACK: actually APPLY the harmonic theta lift (the FOLDING) to the
#   PHOTON / Eisenstein mode (where ζ lives), instead of assuming it stays off the line.
#
#   The weight-2 photon (Eisenstein) eigenvector v (B(ℓ)v=(ℓ+1)v) has UNBOUNDED eigenvalue ℓ+1 (Satake {1,ℓ},
#   off the circle) — that was receipt 44's wall. BUT the harmonic theta lift (Walling: degree-2 spherical
#   harmonic ⇒ weight-4 CUSP forms) is the FOLDING. So FOLD the photon: compute Θ_γ(a) = Σ_i v_i·h(I_i;a), the
#   degree-2 harmonic lift of the photon mode, and ask:
#     (Q1) is Θ_γ ≡ 0?  (does the photon harmonic-lift VANISH — Walling's "degree small vs rank"?)
#     (Q2) if nonzero, what is T_ℓ^(4) Θ_γ / Θ_γ — is the folded photon eigenvalue now WEIGHT-4 DELIGNE-BOUNDED
#          (|a|≤2ℓ^(3/2), on the line) instead of the unbounded ℓ+1?  i.e. does the FOLD put ζ's mode on the line?
#   This is the genuine test of whether the folding/lift transforms the unbounded Eisenstein into a bounded
#   (critical-line) object — the thing receipt 44 did NOT check.
# =============================================================================
from sage.all import BrandtModule, QuadraticForm, ZZ, QQ, vector, matrix, gcd, RR, sqrt

p=167; PREC=80; BM=BrandtModule(p); R=BM.right_ideals(); n=len(R)
def tracegram(I):
    b=I.basis(); return matrix(QQ,4,4,[(b[r]*b[c].conjugate()).reduced_trace() for r in range(4) for c in range(4)])
def cmat(I): return matrix(QQ,[list(b.coefficient_tuple()) for b in I.basis()])
TG=[tracegram(R[i]) for i in range(n)]; G=[(TG[i]/gcd(TG[i].list())).change_ring(ZZ) for i in range(n)]
Cinv=[cmat(R[i]).inverse() for i in range(n)]
w=list(BM.monodromy_weights())                       # w_i ; photon LEFT eigenvector = 1/w_i, RIGHT = all-ones
def htheta(Gi,a,prec):
    svl=QuadraticForm(ZZ,Gi).short_vector_list_up_to_length(prec); Ga=Gi*a; qaa=QQ(a.dot_product(Ga)); c=[QQ(0)]*prec
    for k in range(len(svl)):
        s=QQ(0)
        for x in svl[k]:
            xv=vector(ZZ,x); s+=(Ga.dot_product(xv))**2-qaa/4*xv.dot_product(Gi*xv)
        c[k]=s
    return c
def Tl(co,l,k):
    out=[]
    for nn in range(len(co)):
        if l*nn>=len(co): break
        out.append(co[l*nn]+(l**(k-1)*co[nn//l] if nn%l==0 else 0))
    return out
def isog(l):
    data={i:[] for i in range(n)}
    for i in range(n):
        for J in R[i].cyclic_right_subideals(l):
            for jj in range(n):
                eq=J.is_right_equivalent(R[jj],certificate=True)
                if eq[0]:
                    beta=eq[1]; F=matrix(QQ,[vector(QQ,(beta*ww).coefficient_tuple())*Cinv[i] for ww in R[jj].basis()]).transpose()
                    data[i].append((jj,F)); break
    return data

print("="*84); print(" 45  ATTACK — fold the photon: apply the degree-2 harmonic theta lift to the Eisenstein mode"); print("="*84)

photonR = [QQ(1)]*n                                   # right eigenvector (all-ones), B(ℓ)·1=(ℓ+1)·1
photonL = [QQ(1)/QQ(w[i]) for i in range(n)]          # left eigenvector (mass measure 1/w_i)
for name,v in [("right all-ones", photonR), ("left mass 1/w", photonL)]:
    print(f"\n photon eigenvector ({name}):")
    for a in [vector(ZZ,t) for t in ([1,0,0,0],[1,1,0,0],[0,1,1,0],[1,0,0,1])]:
        Hi=[htheta(G[i],a,PREC) for i in range(n)]
        Theta=[sum(v[i]*Hi[i][m] for i in range(n)) for m in range(PREC)]   # Θ_γ(a) coefficients
        nz=[m for m in range(PREC) if Theta[m]!=0]
        if not nz:
            print(f"   a={a.list()}:  Θ_γ ≡ 0  (photon harmonic-lift VANISHES)"); continue
        # nonzero: test T_ℓ^(4) eigenvalue at ℓ=3 (is the folded photon Deligne-bounded weight-4?)
        l=3; Tt=Tl(Theta,l,4); mm=min(len(Tt), PREC)
        # find eigenvalue: T_ℓΘ should = a_ℓ·Θ if Θ is a Hecke eigenform; estimate ratio on first nonzero coeff
        idx=[m for m in range(1,mm) if Theta[m]!=0][:5]
        ratios=[ (Tt[m]/Theta[m]) for m in idx if Theta[m]!=0 ]
        bound4=2*float(RR(l)**(RR(3)/2))
        print(f"   a={a.list()}:  Θ_γ NONZERO (first nz coeff at m={nz[0]}, value {Theta[nz[0]]}).")
        print(f"      T_3^(4)Θ/Θ on first coeffs {idx}: {[str(r) for r in ratios]}  (weight-4 Deligne bound |a|≤2·3^1.5={bound4:.2f})")

print("\n"+"="*84)
print(" READ: if Θ_γ≡0 ⇒ the photon does NOT harmonic-lift (the fold annihilates ζ's mode — it's purely Eisenstein,")
print("   no weight-4 cuspidal shadow). If Θ_γ≠0 with a Deligne-bounded weight-4 eigenvalue ⇒ the FOLD carries the")
print("   photon onto the weight-4 critical line — a genuine new handle on ζ. The computation decides which. [attacked, not assumed]")
print("="*84)
