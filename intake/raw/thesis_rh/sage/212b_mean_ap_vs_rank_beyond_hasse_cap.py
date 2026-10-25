"""
212b_mean_ap_vs_rank_beyond_hasse_cap.py  (2026-08-23)

Reads 212's raw a_p lists.  Per rank band: mean a_p over good primes in
p-ranges; per-curve least-squares fit of mean a_p on 500<p<=2000 against
rank; fraction of curves with each framework prime bad.
"""
import json, math
d = json.load(open("_out/212_frobenius_angle_saturation_vs_rank.json"))
C = d["curves"]
bands = [(0,5),(6,10),(11,15),(16,20),(21,25),(26,31)]
ranges = [(50,200),(200,500),(500,1000),(1000,2000)]
Q = [2,3,5,7,11,13]
out = {"ranges": ranges, "bands": {}, "fit": {}, "bad_frac": {}}
lines = ["212b mean a_p vs rank beyond the Hasse cap", "",
         "band     n  mean_r |  " + " ".join("%10s" % ("(%d,%d]" % r) for r in ranges) + " | mean_ap[500,2000]/(-r)"]
for lo,hi in bands:
    lst=[c for c in C.values() if lo<=c["rank"]<=hi]
    if not lst: continue
    key="%d-%d"%(lo,hi)
    def band_mean(a,b):
        vals=[]
        for c in lst:
            xs=[ap for p,ap in c["ap_raw"] if a<p<=b]
            if xs: vals.append(sum(xs)/len(xs))
        return sum(vals)/len(vals)
    mr=sum(c["rank"] for c in lst)/len(lst)
    ms=[band_mean(a,b) for a,b in ranges]
    m5=band_mean(500,2000)
    out["bands"][key]={"n":len(lst),"mean_rank":mr,"mean_ap_by_range":ms,"mean_ap_500_2000":m5,"ratio":m5/(-mr)}
    lines.append("%-6s %4d %6.1f | " % (key,len(lst),mr) + " ".join("%10.2f" % m for m in ms) + " | %6.2f" % (m5/(-mr)))
xs=[];ys=[]
for c in C.values():
    v=[ap for p,ap in c["ap_raw"] if 500<p<=2000]
    if v: xs.append(c["rank"]); ys.append(sum(v)/len(v))
n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
sxx=sum((x-mx)**2 for x in xs); sxy=sum((x-mx)*(y-my) for x,y in zip(xs,ys))
b=sxy/sxx; a=my-b*mx; r=sxy/math.sqrt(sxx*sum((y-my)**2 for y in ys))
out["fit"]={"intercept":a,"slope":b,"pearson":r,"n":n,"per_curve":[[x,y] for x,y in zip(xs,ys)]}
lines += ["", "per-curve fit  mean_ap(500<p<=2000) = a + b*rank :  a=%.3f  b=%.3f  pearson=%.3f  n=%d" % (a,b,r,n), "",
          "fraction of curves with framework prime BAD, by band"]
for lo,hi in bands:
    lst=[c for c in C.values() if lo<=c["rank"]<=hi]
    if not lst: continue
    key="%d-%d"%(lo,hi)
    fr={str(q): sum(1 for c in lst if c["framework"][str(q)]["bad"])/len(lst) for q in Q}
    out["bad_frac"][key]=fr
    lines.append("%-6s %4d  " % (key,len(lst)) + "  ".join("q=%d:%.2f" % (q,fr[str(q)]) for q in Q))
json.dump(out, open("_out/212b_mean_ap_vs_rank_beyond_hasse_cap.json","w"), indent=1)
open("_out/212b_mean_ap_vs_rank_beyond_hasse_cap.txt","w").write("\n".join(lines)+"\n")
print("\n".join(lines))
