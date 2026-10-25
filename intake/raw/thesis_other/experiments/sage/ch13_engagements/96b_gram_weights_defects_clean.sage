from sage.all import *
from collections import deque
M = BrandtModule(167); B = M.hecke_matrix(2); n = B.nrows()
ideals = M.right_ideals()
print("="*76)
print(" 96b  clean defects: |Aut| weights from B(2) self-adjointness + the defect Gram forms")
print("="*76)
# weights from w_i B_ij = w_j B_ji  => w_j = w_i * B_ij / B_ji  (propagate on connected graph)
w=[None]*n; w[0]=QQ(1); dq=deque([0])
while dq:
    i=dq.popleft()
    for j in range(n):
        if B[i,j]!=0 and B[j,i]!=0 and w[j] is None:
            w[j]=w[i]*QQ(B[i,j])/QQ(B[j,i]); dq.append(j)
mn=min(w); w=[x/mn for x in w]
print("\n weights w_i (= |Aut_i|/min, the Gram automorphism numbers):")
print("  ", [int(x) if x in ZZ else x for x in w])
print("  sorted:", sorted([int(x) if x in ZZ else x for x in w]))
defects=[i for i in range(n) if w[i]!=1]
print(f"  DEFECTS (w != 1): ideals {defects} with weights {[w[i] for i in defects]}")
print("  (expect two: weight 3 = j=0 |Aut|=6 hexagonal/sqrt-3 ; weight 2 = j=1728 |Aut|=4 square/sqrt-1)")
# now show the Gram forms of the defects
def gram(I):
    bas=list(I.basis())
    G=Matrix(QQ,4,4,lambda a,b:(bas[a]*bas[b].conjugate()).reduced_trace())
    den=lcm([QQ(G[a,b]).denominator() for a in range(4) for b in range(4)])
    Gi=(den*G).change_ring(ZZ); gg=gcd([ZZ(x) for x in Gi.list()])
    return (Gi/gg).change_ring(ZZ)
for i in defects:
    Gp=gram(ideals[i]); R=Gp.LLL_gram(); Gr=R.T*Gp*R
    print(f"\n defect ideal #{i} (weight {w[i]}), LLL-reduced Gram form:")
    print(Gr)
    # CM signature: does it contain a sublattice with the CM symmetry?
    print(f"   min diagonal {min(Gr[a,a] for a in range(4))}, det {Gp.det()}")
