R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3, x^2*y, x^2*z, x*y^2, x*y*z, x*z^2, y^3, y^2*z, y*z^2, z^3]
pts = [(0,0),(1,0),(0,1),(2,3),(3,1),(-1,2),(1,-2),(-2,-1)]
M = matrix(QQ, [[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
phi = EllipticCurve_from_cubic(F+G, [5,2,1], morphism=True)
E = phi.codomain(); Em = E.minimal_model(); im = E.isomorphism_to(Em)
Qm = [im(phi([p[0],p[1],1])) for p in pts]
print("pairwise identities (i,j): Qi==Qj / Qi==-Qj")
for i in range(8):
    for j in range(i+1,8):
        if Qm[i]==Qm[j]: print("  EQ", i, j)
        if Qm[i]==-Qm[j]: print("  NEG", i, j)
# pair sums: collect Qi+Qj values, count coincidences (chord constant kappa)
from collections import Counter
sums = {}
cnt = Counter()
for i in range(8):
    for j in range(i+1,8):
        S = Qm[i]+Qm[j]
        key = str(S)
        cnt[key]+=1
        sums.setdefault(key,[]).append((i,j))
com = [(k,v) for k,v in cnt.items() if v>1]
print("repeated pair-sums (kappa structure): %d distinct repeated values"%len(com))
for k,v in sorted(com, key=lambda t:-t[1])[:6]:
    print("  count=%d pairs=%s val_height=%.3f"%(v, sums[k], RR(Em(eval('lambda:0') and 0) if False else 0) if False else RR((Qm[sums[k][0][0]]+Qm[sums[k][0][1]]).height())))
H = Em.height_pairing_matrix(Qm, precision=100)
print("Gram (3dp):")
for i in range(8):
    print("  "+" ".join("%7.3f"%RR(H[i][j]) for j in range(8)))
