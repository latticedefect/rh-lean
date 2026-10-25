R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3, x^2*y, x^2*z, x*y^2, x*y*z, x*z^2, y^3, y^2*z, y*z^2, z^3]
pts = [(0,0),(1,0),(0,1),(2,3),(3,1),(-1,2),(1,-2),(-2,-1)]
M = matrix(QQ, [[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
C = F + G
phi = EllipticCurve_from_cubic(C, [5,2,1], morphism=True)
E = phi.codomain()
Qs = [phi([p[0],p[1],1]) for p in pts]
# (a) move to minimal model and recompute Gram there
Em = E.minimal_model()
im = E.isomorphism_to(Em)
Qm = [im(Q) for Q in Qs]
H = Em.height_pairing_matrix(Qm, precision=250)
ev = sorted([RR(e) for e in H.eigenvalues()])
print("minimal-model Gram evs:", ["%.3e"%e for e in ev])
rk = sum(1 for e in ev if e > 1e-25)
print("minimal-model gram rank:", rk)
# (b) integer relations via LLL on the Gram kernel, verified EXACTLY
Hs = H.change_ring(RDF)
import numpy as np
w, V = np.linalg.eigh(np.array(Hs))
found = 0
for k in range(8):
    if w[k] < 1e-8:
        v = V[:,k]
        # scale to integers
        for scale in range(1, 60):
            iv = [round(scale*val) for val in v]
            if max(abs(a) for a in iv)==0: continue
            if max(abs(scale*val - r) for val,r in zip(v,iv)) < 0.02*scale**0 + 0.02:
                S = sum(int(iv[i])*Qm[i] for i in range(8))
                if S == Em(0) or S.has_finite_order():
                    print("EXACT RELATION verified:", iv, "-> torsion/zero:", S == Em(0))
                    found += 1
                break
print("exact relations verified:", found)
# (c) P9 collinearity with pairs of the 8
import itertools
P9=(5,2); ncol=0
for a,b in itertools.combinations(pts,2):
    if matrix(QQ,[[a[0],a[1],1],[b[0],b[1],1],[P9[0],P9[1],1]]).det()==0:
        ncol+=1; print("P9 collinear with", a, b)
print("P9-collinear pairs:", ncol)
