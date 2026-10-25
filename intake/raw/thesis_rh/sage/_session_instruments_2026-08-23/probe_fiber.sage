import time
R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
pts = [(8,-6),(4,-1),(-6,4),(-2,8),(-8,1),(-1,-6),(7,5),(7,4)]
M = matrix(QQ,[[m(p[0],p[1],1) for p in [pt]][0] for pt in pts for m in [None]]) if False else matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
for (u,v) in [(1,200),(1,-137),(3,88)]:
    t0=time.time(); C = u*F+v*G
    E = EllipticCurve_from_cubic(C,[8,-6,1],morphism=False)
    t1=time.time()
    Ei = E.global_integral_model()
    t2=time.time()
    D = ZZ(Ei.discriminant()); nd = D.ndigits()
    s=0.0; t3=time.time()
    for p in prime_range(3,800):
        if D % p != 0: s += -int(Ei.ap(p))*float(log(p))/p
    t4=time.time()
    print("(%d:%d) cubic->E %.2fs integral %.2fs [disc %d digits] ap-loop %.2fs  nagao=%.1f"%(u,v,t1-t0,t2-t1,nd,t4-t3,s))
