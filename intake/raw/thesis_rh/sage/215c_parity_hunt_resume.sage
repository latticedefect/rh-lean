"""
215c_parity_hunt_resume.sage (2026-08-23) — resume 215b's hunt with fork
isolation (one @parallel worker per fiber; native crashes lose one fiber,
not the driver), no saturation; plus one mwrank 2-descent attempt on the
top eps=-1 fiber. Reads 215b's scan cells.
"""
import json, os, time
os.makedirs("_out", exist_ok=True)
R = PolynomialRing(QQ,'x,y,z'); x,y,z = R.gens()
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
pts = [(8,-6),(4,-1),(-6,4),(-2,8),(-8,1),(-1,-6),(7,5),(7,4)]
P9 = (QQ(10849624667)/1590258029, QQ(9492212801)/1590258029)
M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
rows = [json.loads(l) for l in open("_out/215b_cells.jsonl")]
neg = sorted([r for r in rows if r[3]==-1], key=lambda r:-r[2])
targets = [(r[0],r[1],r[2]) for r in neg[:12]]
@parallel(ncpus=6, timeout=420)
def hunt(u, v, ng):
    try:
        phi = EllipticCurve_from_cubic(u*F+v*G,[pts[0][0],pts[0][1],1],morphism=True)
        E = phi.codomain(); Em = E.minimal_model(); im = E.isomorphism_to(Em)
        Qm = [im(phi([p[0],p[1],1])) for p in pts[1:]] + [im(phi([P9[0],P9[1],1]))]
        found = []
        try: found = list(Em.point_search(13))
        except Exception: pass
        H = Em.height_pairing_matrix(Qm+[P for P in found], precision=100)
        ev = sorted([RR(e) for e in H.eigenvalues()])
        rk = sum(1 for e in ev if e>1e-8)
        return {"uv":[int(u),int(v)],"nagao":float(ng),"n_found":len(found),"rank_lb":int(rk)}
    except Exception as e:
        return {"uv":[int(u),int(v)],"nagao":float(ng),"error":str(e)[:60]}
resD=[]
t0=time.time()
for (a,kw),res in hunt(targets):
    if not isinstance(res, dict):
        res = {"uv":[int(a[0][0]),int(a[0][1])],"nagao":float(a[0][2]),"error":str(res)[:40]}
    resD.append(res)
    print("HUNT (%s:%s) -> %s (%.0fs)"%(res["uv"][0],res["uv"][1],res.get("rank_lb",res.get("error")),time.time()-t0), flush=True)
# descent attempt on the top fiber
u,v,ng = targets[0]
desc = None
try:
    alarm(900)
    E = EllipticCurve_from_cubic(u*F+v*G,[pts[0][0],pts[0][1],1],morphism=False).minimal_model()
    desc = int(E.rank(only_use_mwrank=True, proof=False))
    cancel_alarm()
    print("DESCENT (%d:%d): mwrank rank = %d"%(u,v,desc), flush=True)
except (AlarmInterrupt, Exception) as e:
    cancel_alarm()
    print("DESCENT (%d:%d) no verdict: %s"%(u,v,str(e)[:60]), flush=True)
best = max([d.get("rank_lb",0) for d in resD]+[desc or 0])
def _conv(o):
    try: return int(o) if o in ZZ else float(o)
    except Exception: return float(o)
json.dump({"targets":targets,"hunt":resD,"descent_top":{"uv":[int(u),int(v)],"rank":desc},"best_rank_lb":int(best)},
          open("_out/215c_parity_hunt_resume.json","w"), indent=1, default=_conv)
open("_out/215c_parity_hunt_resume.txt","w").write("\n".join(
  ["215c parity hunt resume (12 eps=-1 fibers, fork-isolated)"]+
  ["(%s:%s) %s"%(d["uv"][0],d["uv"][1],d.get("rank_lb",d.get("error"))) for d in resD]+
  ["descent top fiber: %s"%desc, "BEST RANK LB: %d"%best])+"\n")
print("BEST RANK LB:", best, flush=True)
