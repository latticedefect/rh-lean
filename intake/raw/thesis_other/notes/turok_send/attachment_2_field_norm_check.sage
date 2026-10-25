"""Field-norm identity on the 240 roots of E8 under the Elser-Sloane projection and its Galois conjugate.
Exact arithmetic in Q(sqrt5).  Run:  sage attachment_2_field_norm_check.sage        (2026-08-30)"""
from itertools import combinations, product
K.<s5> = QuadraticField(5)
phi = (1+s5)/2
sigma = K.hom([-s5])                      # sqrt5 -> -sqrt5   (phi -> -1/phi)
R  = matrix(K, [[1,phi,0,-1,phi,0,0,0],[phi,0,1,phi,0,-1,0,0],[0,1,phi,0,-1,phi,0,0],[0,0,0,0,0,0,phi^2,1/phi]])
Rb = R.apply_map(sigma)
print("R R^T == (5+sqrt5) I_4 :", R*R.T == (5+s5)*identity_matrix(K,4))
roots = []
for i,j in combinations(range(8),2):
    for si,sj in product([1,-1],repeat=2):
        v=[0]*8; v[i]=si; v[j]=sj; roots.append(vector(K,v))
for s in product([1,-1],repeat=8):
    if s.count(-1)%2==0: roots.append(vector(K,[K(x)/2 for x in s]))
print("roots:", len(roots), "  all |r|^2 = 2 :", all(r*r==2 for r in roots))
E  = [(R*r)*(R*r)  for r in roots]
Eb = [(Rb*r)*(Rb*r) for r in roots]
print("|R r|^2      values :", sorted(set(E)),  "  counts:", [E.count(v) for v in sorted(set(E))])
print("|Rbar r|^2   values :", sorted(set(Eb)))
print("|Rbar r|^2 == sigma(|R r|^2) on all roots :", all(Eb[k]==sigma(E[k]) for k in range(len(roots))))
print("|R r|^2 * |Rbar r|^2 values :", sorted(set(E[k]*Eb[k] for k in range(len(roots)))))
P = [e/(5+s5) for e in E]                 # normalised orthogonal projection |P r|^2
print("|P r|^2 values :", sorted(set(P)))
print("trace  |P r|^2 + sigma(|P r|^2) :", sorted(set(p+sigma(p) for p in P)))
print("norm   |P r|^2 * sigma(|P r|^2) :", sorted(set(p*sigma(p) for p in P)), "   Norm(5+sqrt5) =", K(5+s5).norm())
