# 96_ideal_gram_matrices_defects.sage  (Tom: go back to the Gram matrix, see the 2 defect forms)
#   The 15 right-ideal classes of the quaternion order at 167 ARE 15 rank-4 Z-lattices. Their Gram matrices
#   (the reduced-trace / norm form) are what build the Brandt/flip operator. Compute all 15, count minimal
#   vectors (the automorphisms), find the 2 DEFECTS (extra symmetry = j=0 order-6, j=1728 order-4), and see
#   their forms -- the CM structure (j=0 ~ Eisenstein sqrt(-3)/hexagonal; j=1728 ~ Gaussian sqrt(-1)/square).
from sage.all import *
M = BrandtModule(167)
ideals = M.right_ideals()
n = len(ideals)
print("="*78)
print(f" 96  the {n} ideal Gram matrices of B2(167): finding the defect forms")
print("="*78)
rows=[]
for idx, I in enumerate(ideals):
    bas = list(I.basis())
    G = Matrix(QQ,4,4, lambda a,b: (bas[a]*bas[b].conjugate()).reduced_trace())
    den = lcm([QQ(G[a,b]).denominator() for a in range(4) for b in range(4)])
    Gi = (den*G).change_ring(ZZ)
    # primitive
    gg = gcd([ZZ(x) for x in Gi.list()])
    Gp = (Gi/gg).change_ring(ZZ)
    try:
        mn = min(Gp[a,a] for a in range(4))
        sv = pari(Gp).qfminim(mn)
        nmin = int(sv[0])            # # of nonzero vectors of norm <= mn (both signs)
    except Exception as e:
        nmin = -1
    rows.append((idx, Gp, nmin))
print("\n minimal-vector count per ideal (the 2 defects should stand out):")
print("  ", sorted([r[2] for r in rows], reverse=True))
rows.sort(key=lambda r:-r[2])
print("\n --- the top forms (the DEFECTS) ---")
for idx,Gp,nmin in rows[:2]:
    print(f"\n ideal #{idx}: minimal vectors = {nmin}, Gram form (LLL-reduced):")
    print(pari(Gp).qflllgram().mattranspose()*0 + Gp.LLL_gram().transpose()*Gp*Gp.LLL_gram() if False else Gp.LLL_gram() and (Gp.LLL_gram().T*Gp*Gp.LLL_gram()))
print("\n --- a generic form for contrast ---")
idx,Gp,nmin = rows[-1]
print(f" ideal #{idx}: minimal vectors = {nmin}, Gram form (LLL-reduced):")
print(Gp.LLL_gram().T*Gp*Gp.LLL_gram())
print("\n NOTE: defects = the ideals whose order has extra units (j=0 |Aut|=6 hexagonal/Eisenstein sqrt-3;")
print("       j=1728 |Aut|=4 square/Gaussian sqrt-1). These are the CM points where the Gram form has extra symmetry.")
