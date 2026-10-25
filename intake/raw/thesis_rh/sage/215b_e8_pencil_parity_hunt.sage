"""
215b_e8_pencil_parity_hunt.sage  (2026-08-23)

The parity hunt on the E8 pencil (config = receipt 215's). Wide member
scan with minimal_model route: Nagao + root number per fiber; hunt only
eps = -1 fibers (odd analytic rank forced), top by Nagao, point_search
to height 13, saturation against the 8 base sections. Receipts saved.
"""
import json, os, time
from math import log as mlog
os.makedirs("_out", exist_ok=True)
R = PolynomialRing(QQ,'x,y,z'); x,y,z = R.gens()
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
pts = [(8,-6),(4,-1),(-6,4),(-2,8),(-8,1),(-1,-6),(7,5),(7,4)]
P9 = (QQ(10849624667)/1590258029, QQ(9492212801)/1590258029)
M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
def fiber(u,v,morph):
    return EllipticCurve_from_cubic(u*F+v*G,[pts[0][0],pts[0][1],1],morphism=morph)
PRS = [int(p) for p in prime_range(3,800)]
@parallel(ncpus=7)
def scan(chunk):
    out=[]
    for (u,v) in chunk:
        try:
            alarm(40)
            E = fiber(u,v,False); Em = E.minimal_model()
            D = ZZ(Em.discriminant()); apl = Em.aplist(800)
            s=0.0
            for p,a in zip(PRS,apl):
                if D%p!=0: s += -int(a)*mlog(p)/p
            try: eps = int(Em.root_number())
            except Exception: eps = 0
            cancel_alarm()
            out.append([int(u),int(v),float(s),eps])
        except (AlarmInterrupt, Exception):
            cancel_alarm()
    return out
grid = [(u,v) for u in (1,2,3,5) for v in range(-240,241) if v!=0 and gcd(u,v)==1]
chunks = [grid[i::14] for i in range(14)]
t0=time.time(); rows=[]
with open("_out/215b_cells.jsonl","w") as f: pass
for (a,kw),res in scan(chunks):
    rows += res
    with open("_out/215b_cells.jsonl","a") as f:
        for r in res: f.write(json.dumps(r)+"\n")
neg = sorted([r for r in rows if r[3]==-1], key=lambda r:-r[2])
pos = [r for r in rows if r[3]==1]
print("scan: %d fibers %.0fs | eps=-1: %d, eps=+1: %d, eps=?: %d"%(len(rows),time.time()-t0,len(neg),len(pos),len(rows)-len(neg)-len(pos)), flush=True)
print("top eps=-1 by nagao:", [(r[0],r[1],round(r[2],1)) for r in neg[:12]], flush=True)
resD=[]; t0=time.time()
for r in neg[:12]:
    u,v = r[0],r[1]
    try:
        alarm(400)
        phi = fiber(u,v,True); E = phi.codomain()
        Em = E.minimal_model(); im = E.isomorphism_to(Em)
        Qm = [im(phi([p[0],p[1],1])) for p in pts[1:]] + [im(phi([P9[0],P9[1],1]))]
        found = []
        try: found = list(Em.point_search(13))
        except Exception: pass
        allp = Qm + [P for P in found]
        try:
            sat, ind, reg = Em.saturation(allp, max_prime=20)
            H = Em.height_pairing_matrix(sat, precision=100)
        except Exception:
            H = Em.height_pairing_matrix(allp, precision=100)
        ev = sorted([RR(e) for e in H.eigenvalues()])
        rk = sum(1 for e in ev if e>1e-8)
        cancel_alarm()
        resD.append({"uv":[int(u),int(v)],"nagao":r[2],"eps":-1,"n_found":len(found),"rank_lb":int(rk)})
        print("HUNT (%d:%d) nagao=%.1f found=%d RANK>=%d (%.0fs)"%(u,v,r[2],len(found),rk,time.time()-t0), flush=True)
    except (AlarmInterrupt, Exception) as e:
        cancel_alarm()
        resD.append({"uv":[int(u),int(v)],"error":str(e)[:60]})
        print("HUNT (%d:%d) FAIL %s"%(u,v,str(e)[:60]), flush=True)
best = max([d.get("rank_lb",0) for d in resD]+[0])
def _conv(o):
    try: return int(o) if o in ZZ else float(o)
    except Exception: return float(o)
json.dump({"n_scanned":len(rows),"eps_counts":{"-1":len(neg),"+1":len(pos),"0":len(rows)-len(neg)-len(pos)},
           "top_neg":neg[:40],"hunt":resD,"best_rank_lb":int(best)},
          open("_out/215b_e8_pencil_parity_hunt.json","w"), indent=1, default=_conv)
open("_out/215b_e8_pencil_parity_hunt.txt","w").write(
  "215b parity hunt: %d fibers, eps=-1 %d / +1 %d\n"%(len(rows),len(neg),len(pos))
  + "\n".join("(%s:%s) nagao=%.1f found=%s rank_lb=%s"%(d["uv"][0],d["uv"][1],d.get("nagao",0),d.get("n_found","-"),d.get("rank_lb","ERR")) for d in resD)
  + "\nBEST RANK LB: %d\n"%best)
print("BEST RANK LB:", best, flush=True)
