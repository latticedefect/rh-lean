"""
219b_short_p9_hunt_fixed.sage (2026-08-23) — rerun of 219's scan+hunt on
the FOUND short config (P9 height 26), with symmetrized-RDF Gram
eigenvalues and a fixed NO-DATA guard. Same registered predictions.
"""
import json, time
from math import log as mlog
import numpy as np
R = PolynomialRing(QQ,'x,y,z'); x,y,z = R.gens()
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
pts = [(0,4),(-2,0),(4,-4),(4,-3),(-1,-4),(-2,5),(2,2),(-3,-3)]
P9 = (QQ(-26)/7, QQ(24)/7)
M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
PRS=[int(p) for p in prime_range(3,800)]
def gram_rank(E, points):
    H = E.height_pairing_matrix(points, precision=100)
    Hn = np.array([[float(RR(H[i][j])) for j in range(H.ncols())] for i in range(H.nrows())])
    Hn = (Hn+Hn.T)/2.0
    w = np.linalg.eigvalsh(Hn)
    return int(sum(1 for e in w if e>1e-8))
@parallel(ncpus=7, timeout=90)
def scan(u, v):
    try:
        E = EllipticCurve_from_cubic(u*F+v*G,[pts[0][0],pts[0][1],1],morphism=False).minimal_model()
        D = ZZ(E.discriminant()); apl=E.aplist(800)
        s=0.0
        for p,a in zip(PRS,apl):
            if D%p!=0: s += -int(a)*mlog(p)/p
        return [float(s), int(E.root_number())]
    except Exception:
        return None
grid=[(u,v) for u in (1,2,3) for v in range(-80,81) if v!=0 and gcd(u,v)==1]
rows=[]
for (a,kw),res in scan(grid):
    if isinstance(res,list): rows.append([int(a[0]),int(a[1]),res[0],res[1]])
with open("_out/219b_cells.jsonl","w") as f:
    for r in rows: f.write(json.dumps(r)+"\n")
neg=sorted([r for r in rows if r[3]==-1],key=lambda r:-r[2])
print("scan %d fibers; eps=-1: %d; top: %s"%(len(rows),len(neg),[(r[0],r[1],round(r[2],1)) for r in neg[:8]]), flush=True)
@parallel(ncpus=6, timeout=900)
def hunt(u, v, ng):
    try:
        phi = EllipticCurve_from_cubic(u*F+v*G,[pts[0][0],pts[0][1],1],morphism=True)
        E = phi.codomain(); Em = E.minimal_model(); im = E.isomorphism_to(Em)
        Qm = [im(phi([p[0],p[1],1])) for p in pts[1:]] + [im(phi([P9[0],P9[1],1]))]
        found=[]
        try: found=list(Em.point_search(14))
        except Exception: pass
        rk = gram_rank(Em, Qm+[P for P in found])
        return {"uv":[int(u),int(v)],"nagao":float(ng),"n_found":len(found),"rank_lb":rk}
    except Exception as e:
        return {"uv":[int(u),int(v)],"error":str(e)[:60]}
resD=[]
for (a,kw),res in hunt([(r[0],r[1],r[2]) for r in neg[:12]]):
    if not isinstance(res,dict):
        res={"uv":[int(a[0]),int(a[1])],"error":str(res)[:40]}
    resD.append(res)
    print("HUNT (%s:%s) found=%s -> %s"%(res["uv"][0],res["uv"][1],res.get("n_found","-"),res.get("rank_lb",res.get("error"))), flush=True)
best = max([d.get("rank_lb",0) for d in resD]+[0])
def _conv(o):
    try: return int(o) if o in ZZ else float(o)
    except Exception: return float(o)
json.dump({"pts":[[int(a2),int(b2)] for a2,b2 in pts],"p9":[str(P9[0]),str(P9[1])],"p9_height":26,
           "n_scanned":len(rows),"n_neg":len(neg),"hunt":resD,"best_rank_lb":int(best)},
          open("_out/219b_short_p9_hunt_fixed.json","w"), indent=1, default=_conv)
open("_out/219b_short_p9_hunt_fixed.txt","w").write("P9 height 26; scan %d, eps-1 %d\n"%(len(rows),len(neg))
  + "\n".join("(%s:%s) found=%s rank_lb=%s"%(d["uv"][0],d["uv"][1],d.get("n_found","-"),d.get("rank_lb",d.get("error"))) for d in resD)
  + "\nBEST RANK LB: %d\n"%best)
print("BEST RANK LB:", best, flush=True)
