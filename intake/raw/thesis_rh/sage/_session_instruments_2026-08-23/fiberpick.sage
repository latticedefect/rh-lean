R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
pts = [(0,4),(-2,0),(4,-4),(4,-3),(-1,-4),(-2,5),(2,2),(-3,-3)]
P9 = (QQ(-26)/7, QQ(24)/7)
M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
for (u,v) in [(1,1),(1,2),(2,1),(1,3),(1,-2),(3,2)]:
    try:
        C = u*F+v*G
        sing = Curve(C).is_smooth() if False else None
        phi = EllipticCurve_from_cubic(C,[pts[0][0],pts[0][1],1],morphism=True)
        E = phi.codomain(); Em = E.minimal_model(); im = E.isomorphism_to(Em)
        Qm = [im(phi([p[0],p[1],1])) for p in pts[1:]] + [im(phi([P9[0],P9[1],1]))]
        H = Em.height_pairing_matrix(Qm, precision=200)
        d = RealField(200)(H.det())
        ev = sorted([RR(e) for e in H.eigenvalues()])
        print("(%d:%d) det=%.6e  min_ev=%.3e  rank=%d" % (u,v,d,ev[0],sum(1 for e in ev if e>1e-12)), flush=True)
    except Exception as e:
        print("(%d:%d) FAIL %s" % (u,v,str(e)[:50]), flush=True)
