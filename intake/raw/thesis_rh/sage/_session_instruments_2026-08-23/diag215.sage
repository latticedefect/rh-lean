R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3, x^2*y, x^2*z, x*y^2, x*y*z, x*z^2, y^3, y^2*z, y*z^2, z^3]
pts = [(0,0),(1,0),(0,1),(2,3),(3,1),(-1,2),(1,-2),(-2,-1)]
M = matrix(QQ, [[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10))
G = sum(K[1][i]*mons[i] for i in range(10))
P9 = (5,2)
for t0 in [QQ(1), QQ(2), QQ(-1), QQ(1)/2, QQ(3)]:
    C = F + t0*G
    try:
        phi = EllipticCurve_from_cubic(C, [P9[0],P9[1],1], morphism=True)
        E = phi.codomain()
        Qs = [phi([p[0],p[1],1]) for p in pts]
        H = E.height_pairing_matrix(Qs, precision=200)
        ev = sorted([RR(e) for e in H.eigenvalues()])
        rk = sum(1 for e in ev if e > 1e-20)
        det8 = RR(H.det())
        # regulator of the first 7 if rank 7
        H7 = E.height_pairing_matrix(Qs[:7], precision=200)
        det7 = RR(H7.det())
        # sum relation check: is Q1+...+Q8 torsion?
        Ssum = sum(Qs, E(0))
        hs = RR(Ssum.height())
        print("t=%s  gram_rank=%d det8=%.3e det7=%.3e  h(sum Q)=%.4f  smallest_ev=%.2e"%(t0,rk,det8,det7,hs,ev[0]))
    except Exception as e:
        print("t=%s  FAIL %s"%(t0,str(e)[:80]))
