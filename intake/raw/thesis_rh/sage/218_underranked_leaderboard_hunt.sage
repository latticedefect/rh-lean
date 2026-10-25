"""
218_underranked_leaderboard_hunt.sage (2026-08-23)
Candidates: leaderboard entries with template estimate >= listed+3
(receipt 217), ranked by conductor proxy (sum 2 log p over bad primes).
On the most feasible: point_search + mwrank bounds, count independent
points vs listing.
"""
import json, time
from math import log as mlog
d217 = json.load(open("_out/217_occupation_estimator_vs_nagao.json"))
raw = json.load(open("../../05_brandt_hamiltonian/sage/_in/elliptic_rank_leaderboard_2026-08-23.json"))
items = raw["curves"] if "curves" in raw else list(raw.values())[0]
meta = {str(x["id"]): x for x in items if isinstance(x,dict)}
cands=[]
for r in d217["rows"]:
    cid=str(r["id"])
    if cid not in meta: continue
    resid = r["tmpl"] - r["rank"]
    if resid >= 3:
        bp=[int(p) for p in meta[cid]["bad_primes"]]
        proxy=sum(2*mlog(p) for p in bp)
        cands.append((resid, proxy, cid, int(r["rank"]), int(r["tmpl"])))
cands.sort(key=lambda t:(t[1], -t[0]))
print("P-218a: %d candidates with template >= listed+3"%len(cands), flush=True)
for c in cands[:12]: print("  id=%s listed=%d tmpl=%d resid=%d logN_proxy=%.0f"%(c[2],c[3],c[4],int(c[0]),c[1]), flush=True)
out={"n_candidates":len(cands),"candidates":[{"id":c[2],"listed":c[3],"tmpl":c[4],"proxy":c[1]} for c in cands[:20]],"attempts":[]}
t0=time.time()
for resid,proxy,cid,listed,tmpl in cands[:4]:
    try:
        E = EllipticCurve(QQ,[QQ(a) for a in meta[cid]["ainvs"]])
        found=[]
        try: found=list(E.point_search(12))
        except Exception: pass
        n_ind=0
        if found:
            H = E.height_pairing_matrix(found, precision=80)
            ev=sorted([RR(e) for e in H.eigenvalues()])
            n_ind=sum(1 for e in ev if e>1e-6)
        row={"id":cid,"listed":listed,"tmpl":tmpl,"n_found":len(found),"n_independent":int(n_ind),
             "beats_listing":bool(n_ind>listed)}
        out["attempts"].append(row)
        print("ATTEMPT id=%s listed=%d tmpl=%d found=%d indep=%d beats=%s (%.0fs)"%(cid,listed,tmpl,len(found),n_ind,n_ind>listed,time.time()-t0), flush=True)
    except Exception as e:
        out["attempts"].append({"id":cid,"error":str(e)[:60]})
        print("ATTEMPT id=%s FAIL %s"%(cid,str(e)[:60]), flush=True)
    if time.time()-t0>1200: break
def _conv(o):
    try: return int(o) if o in ZZ else float(o)
    except Exception: return float(o)
json.dump(out, open("_out/218_underranked_leaderboard_hunt.json","w"), indent=1, default=_conv)
open("_out/218_underranked_leaderboard_hunt.txt","w").write(json.dumps(out["attempts"],default=_conv,indent=0)+"\n")
print("218 DONE", flush=True)
