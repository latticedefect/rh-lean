import time
R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
pts = [(8,-6),(4,-1),(-6,4),(-2,8),(-8,1),(-1,-6),(7,5),(7,4)]
M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
u,v = 1,200
print("step0: coeffs of member: max digits", max(len(str(c.numerator())) for c in (u*F+v*G).coefficients()), flush=True)
t0=time.time()
E = EllipticCurve_from_cubic(u*F+v*G,[8,-6,1],morphism=False)
print("step1 from_cubic %.2fs; a-inv digits %s"%(time.time()-t0, [len(str(a.numerator())) for a in E.a_invariants()]), flush=True)
t0=time.time()
Ei = E.global_integral_model()
print("step2 integral %.2fs; a-inv digits %s"%(time.time()-t0, [len(str(a)) for a in Ei.a_invariants()]), flush=True)
t0=time.time()
D = ZZ(Ei.discriminant())
print("step3 disc %.2fs; %d digits"%(time.time()-t0, D.ndigits()), flush=True)
t0=time.time()
a3 = Ei.ap(3)
print("step4 first ap %.2fs"%(time.time()-t0), flush=True)
t0=time.time()
s=0.0
for p in prime_range(5,200):
    if D%p!=0: s += -int(Ei.ap(p))*float(log(p))/p
print("step5 ap-loop to 200: %.2fs"%(time.time()-t0), flush=True)
