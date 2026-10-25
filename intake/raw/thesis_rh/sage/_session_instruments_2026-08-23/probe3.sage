R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
pts = [(8,-6),(4,-1),(-6,4),(-2,8),(-8,1),(-1,-6),(7,5),(7,4)]
M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
for v in [1,2,4,8,12,16,24,32,48,64,96]:
    E = EllipticCurve_from_cubic(F+v*G,[8,-6,1],morphism=False)
    d = max(len(str(a.numerator()))+len(str(a.denominator())) for a in E.a_invariants())
    print("v %d digits %d"%(v,d), flush=True)
