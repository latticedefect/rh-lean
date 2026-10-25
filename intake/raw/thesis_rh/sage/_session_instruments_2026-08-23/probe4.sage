import time
R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
pts = [(8,-6),(4,-1),(-6,4),(-2,8),(-8,1),(-1,-6),(7,5),(7,4)]
M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
for v in [1,5,12,40,96,200]:
    t0=time.time()
    E = EllipticCurve_from_cubic(F+v*G,[8,-6,1],morphism=False)
    try:
        alarm(20)
        Em = E.minimal_model()
        cancel_alarm()
        t1=time.time()-t0
        apl = Em.aplist(800)
        print("v %4d: minimal_model %.2fs (disc %d digits) aplist(800) %.2fs" % (v,t1,ZZ(Em.discriminant()).ndigits(),time.time()-t0-t1), flush=True)
    except (AlarmInterrupt, Exception) as e:
        cancel_alarm()
        print("v %4d: minimal_model TIMEOUT/ERR after %.1fs (%s)"%(v,time.time()-t0,str(e)[:40]), flush=True)
