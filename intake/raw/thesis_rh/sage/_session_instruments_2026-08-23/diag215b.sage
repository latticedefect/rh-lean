import itertools
R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3, x^2*y, x^2*z, x*y^2, x*y*z, x*z^2, y^3, y^2*z, y*z^2, z^3]
def pencil(pts):
    M = matrix(QQ, [[m(p[0],p[1],1) for m in mons] for p in pts])
    K = M.right_kernel().basis()
    F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
    Ra = PolynomialRing(QQ,'X,Y'); X,Y = Ra.gens()
    V = Ra.ideal(F(X,Y,1),G(X,Y,1)).variety(QQ)
    base = set((QQ(v[X]),QQ(v[Y])) for v in V)
    ninth = [p for p in base if tuple(p) not in set(map(tuple,pts))]
    return F,G,ninth
def probe(pts, t0, label):
    F,G,ninth = pencil(pts)
    if len(ninth)!=1:
        print(label,"ninth pt issue:",ninth); return
    P9=ninth[0]
    C = F + t0*G
    phi = EllipticCurve_from_cubic(C, [P9[0],P9[1],1], morphism=True)
    E = phi.codomain()
    Qs = [phi([p[0],p[1],1]) for p in pts]
    hs = [RR(Q.height()) for Q in Qs]
    dup = len(Qs) - len(set([tuple(Q) for Q in Qs]))
    zero = sum(1 for Q in Qs if Q == E(0))
    tors = sum(1 for Q in Qs if Q.has_finite_order())
    H = E.height_pairing_matrix(Qs, precision=150)
    ev = sorted([RR(e) for e in H.eigenvalues()])
    rk = sum(1 for e in ev if e > 1e-15)
    print("%s t=%s: gram_rank=%d dup=%d zero=%d torsion=%d heights=%s"%(label,t0,rk,dup,zero,tors,[round(h,2) for h in hs]))
    return E,Qs
pts1 = [(0,0),(1,0),(0,1),(2,3),(3,1),(-1,2),(1,-2),(-2,-1)]
probe(pts1, QQ(1), "cfg1")
pts2 = [(1,3),(4,-1),(-3,2),(2,5),(-1,-4),(5,2),(-2,3),(3,-3)]
# quick general position check for pts2
def gp(pts):
    for a,b,c in itertools.combinations(pts,3):
        if matrix(QQ,[[a[0],a[1],1],[b[0],b[1],1],[c[0],c[1],1]]).det()==0: return False
    return True
print("cfg2 no-3-collinear:", gp(pts2))
probe(pts2, QQ(1), "cfg2")
