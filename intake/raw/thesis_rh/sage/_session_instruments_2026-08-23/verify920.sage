import numpy as np
R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
pts = [(0,4),(-2,0),(4,-4),(4,-3),(-1,-4),(-2,5),(2,2),(-3,-3)]
P9 = (QQ(-26)/7, QQ(24)/7)
M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
u,v = 1,20
phi = EllipticCurve_from_cubic(u*F+v*G,[0,4,1],morphism=True)
E = phi.codomain(); Em = E.minimal_model(); im = E.isomorphism_to(Em)
print("fiber (1:20): conductor digits =", ZZ(Em.conductor()).ndigits(), " root_number =", Em.root_number())
Qm = [im(phi([p[0],p[1],1])) for p in pts[1:]] + [im(phi([P9[0],P9[1],1]))]
found = list(Em.point_search(14))
allp = Qm + [P for P in found]
H = Em.height_pairing_matrix(allp, precision=150)
Hn = np.array([[float(RR(H[i][j])) for j in range(H.ncols())] for i in range(H.nrows())])
Hn = (Hn+Hn.T)/2.0
w = sorted(np.linalg.eigvalsh(Hn))
rk = sum(1 for e in w if e>1e-10)
print("points: 8 sections + %d found; Gram rank = %d; smallest kept ev = %.3e"%(len(found),rk,[e for e in w if e>1e-10][0]))
# independence double-check via saturation on a 9-point independent subset
sub = allp
try:
    sat, ind, reg = Em.saturation(sub, max_prime=10)
    print("saturation basis size =", len(sat), " regulator =", RR(reg))
except Exception as e:
    print("saturation skipped:", str(e)[:60])
print("heights of found points:", sorted(round(float(RR(P.height())),2) for P in found))
