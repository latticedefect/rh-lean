# Pilot: toolchain + timing for a twist rank search with the Nagao selector.
import time
# base curve with full rational 2-torsion (fast 2-descent), rank 0
E = EllipticCurve([0,0,0,-1,0])   # y^2 = x^3 - x  (congruent number base, j=1728)
print("base", E, "cond", E.conductor(), "rank", E.rank())
P = 2000
apbase = {}
t=time.time()
for p in prime_range(3, P):
    if E.has_good_reduction(p):
        apbase[p]=int(E.ap(p))
print("computed a_p up to", P, "in %.1fs, n=%d"%(time.time()-t,len(apbase)))
# fast Nagao of a squarefree twist d (odd, coprime to base bad primes)
def nagao_twist(d):
    s=0.0
    for p,ap in apbase.items():
        if d%p!=0:
            s += -kronecker(d,p)*ap*float(log(p))/p
    return s
# screen odd squarefree d in a range
t=time.time(); cand=[]
for d in range(-2000,2001):
    if d==0: continue
    if not is_squarefree(d): continue
    cand.append((nagao_twist(d),d))
cand.sort(reverse=True)
print("screened %d twists in %.1fs"%(len(cand),time.time()-t))
print("top 8 by Nagao:", [(round(s,2),d) for s,d in cand[:8]])
# rank lower bounds on top few via 2-descent (mwrank, fast for full 2-torsion twists)
t=time.time()
for s,d in cand[:6]:
    Ed = E.quadratic_twist(d)
    try:
        r_lo = Ed.rank(only_use_mwrank=True, proof=False)
        tag = "rank=%d"%r_lo
    except Exception as ex:
        r_lo = Ed.analytic_rank(); tag="analytic_rank~%d"%r_lo
    print("d=%5d nagao=%6.2f  %s  (%.1fs elapsed)"%(d,s,tag,time.time()-t))
