"""
217b_estimator_depth_sweep.py (2026-08-23)

Accuracy-per-depth curves: RMSE of the calibrated Nagao statistic vs the
clip-aware template estimator at prime depths X in {200,500,1000,2000},
same 309 curves (receipt 212 raw a_p). The sieve-cost question: what
depth does the template need to match Nagao at 2000?
"""
import json, math
d = json.load(open("_out/212_frobenius_angle_saturation_vs_rank.json"))
C = list(d["curves"].values())
c0 = 0.80
def fit(xs,ys):
    n=len(xs);mx=sum(xs)/n;my=sum(ys)/n
    b=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
    return my-b*mx,b
def rmse(pred,true): return math.sqrt(sum((p-t)**2 for p,t in zip(pred,true))/len(true))
depths=[200,500,1000,2000]
rk=[c["rank"] for c in C]
out={"depths":depths,"rows":{}}
print("depth |  nagao RMSE | template RMSE")
for X in depths:
    nag=[]; tmpl=[]
    for c in C:
        ap=[(p,a) for p,a in c["ap_raw"] if p<=X]
        nag.append(sum(-a*math.log(p)/p for p,a in ap))
        best=(1e18,0)
        for r in range(0,41):
            sse=sum((1.0/p)*(a+min(r,c0*2*math.sqrt(p)))**2 for p,a in ap if p>=5)
            if sse<best[0]: best=(sse,r)
        tmpl.append(best[1])
    aN,bN=fit(nag,rk)
    nag_hat=[aN+bN*v for v in nag]
    rN=rmse(nag_hat,rk); rT=rmse(tmpl,rk)
    out["rows"][str(X)]={"nagao_rmse":rN,"template_rmse":rT}
    print("%5d |    %6.2f   |    %6.2f" % (X,rN,rT))
json.dump(out,open("_out/217b_estimator_depth_sweep.json","w"),indent=1)
open("_out/217b_estimator_depth_sweep.txt","w").write(
  "\n".join("X=%s nagao %.2f template %.2f"%(X,out["rows"][str(X)]["nagao_rmse"],out["rows"][str(X)]["template_rmse"]) for X in depths)+"\n")
