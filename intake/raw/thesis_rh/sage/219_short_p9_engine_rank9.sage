"""
219_short_p9_engine_rank9.sage (2026-08-23)
Sample fully-general 8-point configs (215's three conditions incl. the
ninth point), keep the config minimizing the ninth point's height;
scan its pencil for root numbers; parity-hunt eps=-1 fibers at
point_search height 14.
"""
import json, time, itertools, random
from math import log as mlog
random.seed(int(219))
R = PolynomialRing(QQ,'x,y,z'); x,y,z = R.gens()
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
cm = [x^2,x*y,x*z,y^2,y*z,z^2]
def tri(P):
    for a,b,c in itertools.combinations(P,3):
        if matrix(QQ,[[a[0],a[1],1],[b[0],b[1],1],[c[0],c[1],1]]).det()==0: return True
    return False
def con(P):
    for six in itertools.combinations(P,6):
        if matrix(QQ,[[m(p[0],p[1],1) for m in cm] for p in six]).rank()<6: return True
    return False
def nosing(pts9):
    for i,Pt in enumerate(pts9):
        rows=[[m(Q2[0],Q2[1],1) for m in mons] for j,Q2 in enumerate(pts9) if j!=i]
        rows += [[m.derivative(x)(Pt[0],Pt[1],1) for m in mons],
                 [m.derivative(y)(Pt[0],Pt[1],1) for m in mons],
                 [m(Pt[0],Pt[1],1) for m in mons]]
        if matrix(QQ,rows).rank()<10: return False
    return True
best=None; t0=time.time(); acc=0; tries=0
while time.time()-t0<420:
    tries+=1
    P = random.sample([(a,b) for a in range(-6,7) for b in range(-6,7)],8)
    if tri(P) or con(P): continue
    M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in P])
    K = M.right_kernel().basis()
    if len(K)!=2: continue
    F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
    Ra = PolynomialRing(QQ,'X,Y'); X,Y = Ra.gens()
    try: V = Ra.ideal(F(X,Y,1),G(X,Y,1)).variety(QQ)
    except Exception: continue
    if len(V)!=9: continue
    base=[(QQ(v[X]),QQ(v[Y])) for v in V]
    ninth=[p for p in base if tuple(p) not in set(map(tuple,P))]
    if len(ninth)!=1: continue
    P9=ninth[0]; nine=P+[P9]
    if tri(nine) or con(nine) or not nosing(nine): continue
    acc+=1
    h = max(abs(P9[0].numerator()),P9[0].denominator(),abs(P9[1].numerator()),P9[1].denominator())
    if best is None or h<best[0]: best=(h,P,P9,F,G); print("  new best P9 height %s at accept %d (try %d)"%(h,acc,tries), flush=True)
h,pts,P9,F,G = best
print("CONFIG: P9 height %s, pts=%s, P9=%s (accepted %d of %d tries)"%(h,pts,(P9[0],P9[1]),acc,tries), flush=True)
PRS=[int(p) for p in prime_range(3,800)]
@parallel(ncpus=7, timeout=60)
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
    if res: rows.append([int(a[0]),int(a[1]),res[0],res[1]])
neg=sorted([r for r in rows if r[3]==-1],key=lambda r:-r[2])
print("scan %d fibers; eps=-1: %d; top: %s"%(len(rows),len(neg),[(r[0],r[1],round(r[2],1)) for r in neg[:8]]), flush=True)
@parallel(ncpus=6, timeout=600)
def hunt(u, v, ng):
    try:
        phi = EllipticCurve_from_cubic(u*F+v*G,[pts[0][0],pts[0][1],1],morphism=True)
        E = phi.codomain(); Em = E.minimal_model(); im = E.isomorphism_to(Em)
        Qm = [im(phi([p[0],p[1],1])) for p in pts[1:]] + [im(phi([P9[0],P9[1],1]))]
        found=[]
        try: found=list(Em.point_search(14))
        except Exception: pass
        H = Em.height_pairing_matrix(Qm+[P for P in found], precision=100)
        ev=sorted([RR(e) for e in H.eigenvalues()])
        return {"uv":[int(u),int(v)],"nagao":float(ng),"n_found":len(found),
                "rank_lb":int(sum(1 for e in ev if e>1e-8))}
    except Exception as e:
        return {"uv":[int(u),int(v)],"error":str(e)[:60]}
resD=[]
for (a,kw),res in hunt([(r[0],r[1],r[2]) for r in neg[:10]]):
    if not isinstance(res,dict):
        res={"uv":[int(a[0][0]),int(a[0][1])],"error":str(res)[:40]}
    resD.append(res)
    print("HUNT (%s:%s) -> %s"%(res["uv"][0],res["uv"][1],res.get("rank_lb",res.get("error"))), flush=True)
best_rk = max([d.get("rank_lb",0) for d in resD]+[0])
def _conv(o):
    try: return int(o) if o in ZZ else float(o)
    except Exception: return float(o)
json.dump({"p9_height":int(h),"pts":[[int(a),int(b)] for a,b in pts],"p9":[str(P9[0]),str(P9[1])],
           "n_scanned":len(rows),"n_neg":len(neg),"hunt":resD,"best_rank_lb":int(best_rk)},
          open("_out/219_short_p9_engine_rank9.json","w"), indent=1, default=_conv)
open("_out/219_short_p9_engine_rank9.txt","w").write("P9 height %s; best rank lb %d\n"%(h,best_rk)
  + "\n".join("(%s:%s) %s"%(d["uv"][0],d["uv"][1],d.get("rank_lb",d.get("error"))) for d in resD)+"\n")
print("BEST RANK LB:", best_rk, flush=True)
