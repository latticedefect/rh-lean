"""
217_occupation_estimator_vs_nagao.py (2026-08-23)

Does the two-regime (clip-aware) template estimator beat the Nagao
statistic at reading rank from fixed prime depth? Data: receipt 212's
raw a_p (p <= 2000), 309 curves, true ranks 0..31.
Estimators (all from the same data):
  E1 Nagao-2000 (receipt 212's column), calibrated by global linear fit
  E2 mean -a_p on (500,2000]  (the free-field DC readout)
  E3 template MLE: r_hat = argmax_r sum_p logL(a_p | clip model_r)
     model: a_p ~ -min(r, 2 sqrt p * c0) + noise(sd = s0 sqrt p /
     sqrt(p)^0 ...) -- implemented as least squares against
     mu_r(p) = -min(r, c0*2*sqrt(p)) with per-p weight 1/p (variance
     of a_p ~ p under Sato-Tate), c0 the measured occupation 0.80.
Metric: RMSE and MAE of r_hat vs true rank; Spearman.
"""
import json, math
d = json.load(open("_out/212_frobenius_angle_saturation_vs_rank.json"))
C = list(d["curves"].values())
c0 = 0.80
def est_template(ap, rmax=40):
    best=(1e18,0)
    for r in range(0,rmax+1):
        sse=0.0
        for p,a in ap:
            if p<5: continue
            mu = -min(r, c0*2*math.sqrt(p))
            w = 1.0/p          # var(a_p) ~ p (Sato-Tate)
            sse += w*(a-mu)**2
        if sse<best[0]: best=(sse,r)
    return best[1]
def est_dc(ap):
    v=[a for p,a in ap if 500<p<=2000]
    return -sum(v)/len(v) if v else 0.0
rows=[]
for c in C:
    ap=c["ap_raw"]
    rows.append({"id":c["id"],"rank":c["rank"],"nagao":c["nagao_2000"],
                 "dc":est_dc(ap),"tmpl":est_template(ap)})
# calibrate nagao and dc by least squares to rank (fair: same data both)
import statistics
def fit(xs,ys):
    n=len(xs);mx=sum(xs)/n;my=sum(ys)/n
    b=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
    return my-b*mx,b
rk=[r["rank"] for r in rows]
aN,bN = fit([r["nagao"] for r in rows],rk)
aD,bD = fit([r["dc"] for r in rows],rk)
for r in rows:
    r["nagao_hat"]=aN+bN*r["nagao"]; r["dc_hat"]=aD+bD*r["dc"]
def rmse(key): return math.sqrt(sum((r[key]-r["rank"])**2 for r in rows)/len(rows))
def mae(key): return sum(abs(r[key]-r["rank"]) for r in rows)/len(rows)
out={"n":len(rows),"c0":c0,
     "nagao":{"rmse":rmse("nagao_hat"),"mae":mae("nagao_hat")},
     "dc":{"rmse":rmse("dc_hat"),"mae":mae("dc_hat")},
     "template":{"rmse":rmse("tmpl"),"mae":mae("tmpl")},
     "rows":[{k:r[k] for k in ("id","rank","nagao_hat","dc_hat","tmpl")} for r in rows]}
json.dump(out,open("_out/217_occupation_estimator_vs_nagao.json","w"),indent=1)
L=["217 estimator shootout (same data, p<=2000, n=%d)"%len(rows),
   "nagao (calibrated):    RMSE %.2f  MAE %.2f"%(out["nagao"]["rmse"],out["nagao"]["mae"]),
   "DC mean (calibrated):  RMSE %.2f  MAE %.2f"%(out["dc"]["rmse"],out["dc"]["mae"]),
   "template (clip-aware): RMSE %.2f  MAE %.2f"%(out["template"]["rmse"],out["template"]["mae"])]
open("_out/217_occupation_estimator_vs_nagao.txt","w").write("\n".join(L)+"\n")
print("\n".join(L))
# worst misses of the best estimator
best_key = min([("nagao_hat","nagao"),("dc_hat","dc"),("tmpl","template")],key=lambda t:rmse(t[0]))
print("best:", best_key[1])
miss=sorted(rows,key=lambda r:-abs(r[best_key[0]]-r["rank"]))[:5]
print("worst misses:", [(r["id"],r["rank"],round(float(r[best_key[0]]),1)) for r in miss])
