import time, numpy as np
E = EllipticCurve([0,0,0,-1,0])            # y^2 = x^3 - x
Pb = 8000
prs = [p for p in prime_range(3, Pb) if p!=2]
ap = np.array([int(E.ap(p)) for p in prs], dtype=np.float64)
w  = np.array([float(log(p))/p for p in prs], dtype=np.float64)
qr = [np.array([kronecker(r,p) for r in range(p)], dtype=np.float64) for p in prs]
DMAX = 1000000
t=time.time()
# numpy squarefree sieve
sf = np.ones(DMAX+1, dtype=bool); sf[0]=False
for p in prime_range(2, int(DMAX**0.5)+1):
    sf[p*p::p*p]=False
ds = np.nonzero(sf[1:])[0]+1
score = np.zeros(len(ds), dtype=np.float64)
for j,p in enumerate(prs):
    score += -qr[j][np.mod(ds,p)]*ap[j]*w[j]
print("screened %d squarefree d<=%d in %.1fs; max nagao=%.1f"%(len(ds),DMAX,time.time()-t,score.max()))
order=np.argsort(-score)
def rank_lb(Em, budget=8):
    t0=time.time(); lb=0
    # point search for low-height independent points
    try:
        pts=Em.point_search(12, rank_bound=None)
        if pts:
            lb=max(lb, Em.saturation([P for P in pts])[0].__len__() if False else Em.rank_bound() if False else 0)
    except Exception: pass
    # mwrank lower bound (proof=False)
    try:
        r=Em.rank(only_use_mwrank=True, proof=False); lb=max(lb,r)
    except Exception:
        try: lb=max(lb, Em.rank(proof=False))
        except Exception: pass
    return lb
t=time.time(); best=(-1,None); tested=0
for idx in order[:120]:
    d=int(ds[idx]); s=float(score[idx])
    for dd in (d,-d):
        Em=E.quadratic_twist(dd).minimal_model()
        try: r=Em.rank(only_use_mwrank=True, proof=False)
        except Exception: r=-1
        tested+=1
        if r>best[0]:
            best=(r,dd); print("  new best rank=%d at d=%d (nagao=%.1f, %.0fs)"%(r,dd,s,time.time()-t))
        if time.time()-t>200: break
    if time.time()-t>200: break
print("tested %d twists; BEST rank=%d at d=%s"%(tested,best[0],best[1]))
# validate selector: rank vs nagao on a random control sample of same size
