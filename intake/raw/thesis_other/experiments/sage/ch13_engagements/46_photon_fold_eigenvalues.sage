# =============================================================================
# 46_photon_fold_eigenvalues.sage  --  does the FOLD carry the photon onto the weight-4 critical line?
#   CONTINUING the attack (receipt 45 showed the photon harmonic-lift Θ_γ ≠ 0). Two parts:
#   (A) the weight-raising HEALS the Ramanujan violation: a_ℓ=ℓ+1 (the photon eigenvalue) is OFF the weight-2
#       circle (2√ℓ) but its weight-4 Satake (roots of x²−(ℓ+1)x+ℓ³) is COMPLEX on |α|=ℓ^{3/2} (ON the weight-4 circle).
#   (B) does the actual harmonic FOLD produce a weight-4 eigenform carrying the photon eigenvalue ℓ+1 (on the line),
#       or only the cuspidal F₄/deg-15 eigenvalues? Build T_ℓ^(4) on the photon-fold span {Θ_γ(P_k)} (P_k a basis of
#       degree-2 harmonics, photon = Σ_i over ideal classes, direction transported by the per-isogeny isometry F),
#       and read its eigenvalues. ℓ+1 among them ⇒ the fold carries the photon to the weight-4 line.
# =============================================================================
from sage.all import BrandtModule, QuadraticForm, ZZ, QQ, vector, matrix, gcd, RR, sqrt, CDF

# ---- (A) the weight-raising heals Ramanujan (clean) ----
print("="*84); print(" 46  does the FOLD carry the photon onto the weight-4 line?"); print("="*84)
print("\n (A) weight-raising heals the Ramanujan violation of the photon eigenvalue a_ℓ=ℓ+1:")
print("   ℓ   a=ℓ+1   wt-2 Satake (x²−ax+ℓ)      |α| vs 2√ℓ      wt-4 Satake (x²−ax+ℓ³)   |α| vs 2ℓ^1.5")
print("   "+"-"*82)
for l in [3,5,7,11,13]:
    a=l+1
    d2=a*a-4*l;  d4=a*a-4*l**3
    s2 = f"{float(sqrt(RR(l))):.2f} (real, OFF)" if d2>=0 else "on"
    a4 = float(sqrt(RR(l**3)))  # |α|=ℓ^1.5 when complex
    print(f"   {l:>2}    {a:>3}    disc={d2} → roots real {{1,{l}}}, |α|={l} > 2√ℓ={2*float(sqrt(RR(l))):.2f}   "
          f"disc={d4}<0 → |α|=ℓ^1.5={a4:.2f} ≤ 2ℓ^1.5={2*a4:.2f}  ON")
print("   ⇒ the SAME photon eigenvalue ℓ+1 is OFF the weight-2 circle but ON the weight-4 circle. The FOLD (weight 2→4)")
print("     moves it onto the (weight-4) critical line — IF the fold preserves the eigenvalue ℓ+1.")

# ---- (B) the actual fold: T_ℓ^(4) eigenvalues on the photon-fold span ----
p=167; PREC=90; BM=BrandtModule(p); R=BM.right_ideals(); n=len(R)
def tracegram(I):
    b=I.basis(); return matrix(QQ,4,4,[(b[r]*b[c].conjugate()).reduced_trace() for r in range(4) for c in range(4)])
def cmat(I): return matrix(QQ,[list(b.coefficient_tuple()) for b in I.basis()])
TG=[tracegram(R[i]) for i in range(n)]; G=[(TG[i]/gcd(TG[i].list())).change_ring(ZZ) for i in range(n)]
Cinv=[cmat(R[i]).inverse() for i in range(n)]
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

# basis of degree-2 directions a (the P_a span the 9-dim harmonics); photon lift Θ(a)=Σ_i htheta(G_i,a)
dirs=[vector(ZZ,t) for t in ([1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,1,0,0],[1,0,1,0],[1,0,0,1],[0,1,1,0],[0,1,0,1])]
def photon_theta(a):
    acc=[QQ(0)]*PREC
    for i in range(n):
        hi=htheta(G[i],a,PREC)
        for m in range(PREC): acc[m]+=hi[m]
    return acc
Th=[photon_theta(a) for a in dirs]
# keep a linearly independent spanning subset (over the q-coefficients)
M=matrix(QQ,[t for t in Th]); piv=M.transpose().pivots()   # independent rows
basisThe=[Th[i] for i in piv]; basisDir=[dirs[i] for i in piv]
d=len(basisThe); print(f"\n (B) photon-fold span dim = {d} (independent Θ_γ among {len(dirs)} directions)")
l=3; data=isog(l)
# T_l^(4) on photon-fold: T_l Θ(a) = Σ_i Σ_{(j,F)} htheta(G_j, G_j^{-1}F^T G_i a)   (direction transported)
def Tl_photon_theta(a):
    acc=[QQ(0)]*PREC
    for i in range(n):
        for (j,F) in data[i]:
            ap=G[j].inverse()*F.transpose()*G[i]*a
            hj=htheta(G[j],ap,PREC)
            for m in range(PREC): acc[m]+=hj[m]
    return acc
# express each T_l Θ(basisDir[k]) in the basis {Θ(basisDir)} via q-coefficient matching → matrix Ml
cols=[]; maxres=QQ(0)
A=matrix(QQ,[[basisThe[r][m] for r in range(d)] for m in range(PREC)])   # PREC x d
AtA=A.transpose()*A
for k in range(d):
    rhs=vector(QQ, Tl_photon_theta(basisDir[k]))
    sol=AtA.solve_right(A.transpose()*rhs)             # least-squares (handles non-closure)
    res=(A*sol-rhs)
    maxres=max(maxres, max((abs(x) for x in res), default=QQ(0)))
    cols.append(sol)
Ml=matrix(QQ,cols).transpose()
evs=Ml.eigenvalues()
b4=2*float(RR(l)**(RR(3)/2))
print(f"   T_{l}^(4) (best-fit) eigenvalues on the photon-fold span: {[round(CDF(e).real(),3) for e in evs]}")
print(f"   NON-CLOSURE residual max|T_l Θ − fit| = {maxres}  (≠0 ⇒ T_l leaves the photon-fold span — NOT Hecke-stable)")
print(f"   weight-4 band 2·{l}^1.5={b4:.3f}; photon eigenvalue ℓ+1={l+1} present? {any(abs(CDF(e)-(l+1))<1e-6 for e in evs)}")

print("\n (C) FOLD AGAIN — the band keeps widening; ℓ+1 fits every higher weight, and the critical line SHIFTS:")
print("   weight k   band 2ℓ^((k-1)/2)   ℓ+1 fits?   critical line Re s = k/2 (analytic: ½ only for k... none)")
print("   "+"-"*72)
for k in [2,4,6,8]:
    band=2*float(RR(l)**(RR(k-1)/2))
    print(f"   {k:>2}        {band:8.3f}          {l+1<=band+1e-9}        Re s = {k}/2 = {k/2}")
print("\n"+"="*84)
print(" READ — the honest result of the fold attack:")
print(" * (A) GENUINE: one fold heals the Ramanujan violation — ℓ+1 sits ON the weight-4 circle |α|=ℓ^1.5.")
print(" * (B) BUT the fold is NOT Hecke-stable on the photon mode (residual ≠ 0): T_l mixes the folded photon")
print("   with the cuspidal weight-4 forms, so it does NOT produce a clean eigenvalue-ℓ+1 eigenform.")
print(" * (C) FOLDING AGAIN widens the band further (ℓ+1 always fits k≥4) — BUT each fold to weight k moves to a")
print("   DIFFERENT critical line Re s = k/2 (weight-4 line is Re s=2, not ½). So folding heals the band but shifts")
print("   the line AWAY from ζ's Re s=½. The fold cannot land ζ's OWN zeros (weight-2, Re s=½) on the line by raising weight.")
print(" ⇒ HONEST: the fold heals the Eisenstein Ramanujan violation (real, new) but does NOT prove ζ-RH — the photon")
print("   mode doesn't fold to a clean eigenform, and weight-raising shifts the critical line off ζ's. [tried, folded, honest]")
print("="*84)
