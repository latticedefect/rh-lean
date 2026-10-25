import time
R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3, x^2*y, x^2*z, x*y^2, x*y*z, x*z^2, y^3, y^2*z, y*z^2, z^3]
pts = [(0,0),(1,0),(0,1),(2,3),(3,1),(-1,2),(1,-2),(-2,-1)]
M = matrix(QQ, [[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
C = F + G   # t=1
phi = EllipticCurve_from_cubic(C, [5,2,1], morphism=True)
E = phi.codomain()
print("t=1 fiber; c-invs digits:", max(len(str(a.numerator())) for a in E.a_invariants()))
t=time.time()
try:
    Em = E.minimal_model()
    print("minimal model found (%.0fs)"%(time.time()-t))
except Exception as e:
    Em = E; print("no minimal model:", str(e)[:60])
t=time.time()
try:
    lo, hi = Em.rank_bounds(proof=False)
    print("mwrank bounds: %s..%s  (%.0fs)"%(lo,hi,time.time()-t))
except Exception as e:
    print("rank_bounds failed:", str(e)[:100])
    try:
        r = Em.rank(proof=False)
        print("rank(proof=False)=%s (%.0fs)"%(r,time.time()-t))
    except Exception as e2:
        print("rank failed:", str(e2)[:100])
