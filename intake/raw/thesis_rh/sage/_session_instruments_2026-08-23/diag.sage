import time
E = EllipticCurve([0,0,0,-1,0])
# top-Nagao d's from the 10^6 run + the rank-4 winner
cands = [652161, 786910, 33299, 46754, 114810, 70273]
for d in cands:
    for dd in (d,):
        Em = E.quadratic_twist(dd).minimal_model()
        t=time.time()
        try: ar = Em.analytic_rank()
        except Exception as e: ar = "err"
        t1=time.time()-t
        # cheap point-search lower bound
        t=time.time()
        try:
            pts = Em.point_search(10)
            # independent count via saturation of found points
            if pts:
                from sage.all import Matrix
                indep = Em.saturation(pts)[0]
                pr = len(indep)
            else: pr=0
        except Exception: pr="err"
        t2=time.time()-t
        try: mw = Em.rank(only_use_mwrank=True, proof=False)
        except Exception: mw="err"
        print("d=%7d  analytic_rank=%s (%.0fs)  ptsearch_indep=%s (%.0fs)  mwrank=%s"%(dd,ar,t1,pr,t2,mw))
