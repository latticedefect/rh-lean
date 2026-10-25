import time, numpy as np
# Base: congruent-number curve y^2 = x^3 - x (full 2-torsion, cond 32).
# quadratic_twist(d) = the congruent-number curve for d; Rogers' rank-7 record lives here.
E = EllipticCurve([0,0,0,-1,0])
BAD = set([2])
Pb = 5000
prs = [p for p in prime_range(3, Pb) if p not in BAD]
ap = np.array([int(E.ap(p)) for p in prs], dtype=np.float64)
w  = np.array([float(log(p))/p for p in prs], dtype=np.float64)
# QR lookup per prime: qr[j][r] = legendre(r,p) in {-1,0,1}
qr = []
for p in prs:
    t = np.zeros(p, dtype=np.float64)
    for r in range(p): t[r] = kronecker(r, p)
    qr.append(t)
print("base ready: %d primes to %d"%(len(prs), Pb))

DMAX = 200000
t=time.time()
ds = np.arange(1, DMAX+1)
# squarefree odd mask (twist by even d duplicates; keep odd, both signs handled via kronecker sign later)
sf = np.array([1 if is_squarefree(int(d)) else 0 for d in ds], dtype=bool)
ds = ds[sf]
score = np.zeros(len(ds), dtype=np.float64)
for j,p in enumerate(prs):
    res = np.mod(ds, p)
    chi = qr[j][res]           # kronecker(d,p)
    score += -chi * ap[j] * w[j]
print("screened %d squarefree d up to %d in %.1fs"%(len(ds), DMAX, time.time()-t))
order = np.argsort(-score)
top = [(float(score[i]), int(ds[i])) for i in order[:40]]
print("top 12 by Nagao:", [(round(s,1),d) for s,d in top[:12]])

# descent on the top candidates (both +d and -d); mwrank fast with 2-torsion
t=time.time(); best=(-1,None)
seen=set()
for s,d in top:
    for dd in (d,-d):
        if dd in seen: continue
        seen.add(dd)
        Ed = E.quadratic_twist(dd)
        Em = Ed.minimal_model()
        try:
            r = Em.rank(only_use_mwrank=True, proof=False)
        except Exception:
            try: r = Em.rank(proof=False)
            except Exception: r = -1
        if r>best[0]: best=(r,dd)
        print("d=%7d nagao=%6.1f rank=%2d  cond~%s  (%.0fs)"%(dd,s,r,Em.conductor().ndigits() if r>=0 else '?',time.time()-t))
        if time.time()-t>220: break
    if time.time()-t>220: break
print("BEST:", best)
