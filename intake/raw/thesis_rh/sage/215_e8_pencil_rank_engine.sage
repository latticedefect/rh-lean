"""
215_e8_pencil_rank_engine.sage  (2026-08-23)

The E8 pencil rank engine. Part A: rejection-sample 8 rational points in
FULL general position (no 3 of the 9 base points collinear, no 6 of the 9
co-conic, no member cubic singular at any base point). Part B: verify the
8 base sections independent at test fibers (Gram rank, minimal model).
Part C: Nagao scan over pencil members u*F+v*G. Part D: excess-point hunt
+ saturation on top fibers; certified rank lower bounds. Receipts saved.
"""
import json, os, time, itertools, random
from math import sqrt as msqrt, log as mlog

random.seed(int(20260823))
OUTJ = "_out/215_e8_pencil_rank_engine.json"
OUTT = "_out/215_e8_pencil_rank_engine.txt"
CELLS = "_out/215_cells.jsonl"
os.makedirs("_out", exist_ok=True)

R = PolynomialRing(QQ, 'x,y,z'); x,y,z = R.gens()
mons = [x^3, x^2*y, x^2*z, x*y^2, x*y*z, x*z^2, y^3, y^2*z, y*z^2, z^3]
conic_mons = [x^2, x*y, x*z, y^2, y*z, z^2]

def no3collinear(P):
    for a,b,c in itertools.combinations(P,3):
        if matrix(QQ,[[a[0],a[1],1],[b[0],b[1],1],[c[0],c[1],1]]).det()==0: return False
    return True
def no6conic(P):
    for six in itertools.combinations(P,6):
        M = matrix(QQ,[[m(p[0],p[1],1) for m in conic_mons] for p in six])
        if M.rank()<6: return False
    return True
def no_singular_member(pts9):
    # for each base point: no cubic through all 9-1 others AND singular at it
    for i,P in enumerate(pts9):
        rows=[]
        for j,Q2 in enumerate(pts9):
            if j==i: continue
            rows.append([m(Q2[0],Q2[1],1) for m in mons])
        for dm in [ [m.derivative(x)(P[0],P[1],1) for m in mons],
                    [m.derivative(y)(P[0],P[1],1) for m in mons],
                    [m(P[0],P[1],1) for m in mons] ]:
            rows.append(dm)
        if matrix(QQ,rows).rank() < 10: return False   # 11x10; rank<10 => singular member exists
    return True

def build(ptset):
    M = matrix(QQ, [[m(p[0],p[1],1) for m in mons] for p in ptset])
    K = M.right_kernel().basis()
    if len(K)!=2: return None
    F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
    Ra = PolynomialRing(QQ,'X,Y'); X,Y = Ra.gens()
    try: V = Ra.ideal(F(X,Y,1),G(X,Y,1)).variety(QQ)
    except Exception: return None
    base = [(QQ(v[X]),QQ(v[Y])) for v in V]
    if len(base)!=9: return None
    ninth = [p for p in base if tuple(p) not in set(map(tuple,ptset))]
    if len(ninth)!=1: return None
    return F,G,ninth[0]

# ---- Part A: config search ----
t0=time.time(); tried=0; cfg=None
while cfg is None:
    tried+=1
    P = random.sample([(a,b) for a in range(-9,10) for b in range(-9,10)],8)
    if not no3collinear(P): continue
    if not no6conic(P): continue
    got = build(P)
    if got is None: continue
    F,G,P9 = got
    nine = P+[P9]
    if not no3collinear(nine): continue
    if not no6conic(nine): continue
    if not no_singular_member(nine): continue
    cfg=(P,P9,F,G)
pts,P9,F,G = cfg
print("CONFIG after %d tries (%.0fs): pts=%s ninth=%s"%(tried,time.time()-t0,pts,(P9[0],P9[1])), flush=True)

# ---- Part B: verify sections at test fibers ----
def fiber(u,v,morph):
    C = u*F + v*G
    return EllipticCurve_from_cubic(C, [pts[0][0],pts[0][1],1], morphism=morph)
ver=[]
for (u,v) in [(1,1),(1,-1)]:
    try:
        phi = fiber(u,v,True); E = phi.codomain()
        Em = E.minimal_model(); im = E.isomorphism_to(Em)
        Qm = [im(phi([p[0],p[1],1])) for p in pts[1:]] + [im(phi([P9[0],P9[1],1]))]
        H = Em.height_pairing_matrix(Qm, precision=120)
        ev = sorted([RR(e) for e in H.eigenvalues()])
        rk = sum(1 for e in ev if e>1e-10)
        ver.append({"uv":[int(u),int(v)],"gram_rank":int(rk),"reg8":float(RR(H.det()))})
        print("verify (%d:%d): gram_rank=%d det=%.3e"%(u,v,rk,RR(H.det())), flush=True)
    except Exception as e:
        ver.append({"uv":[int(u),int(v)],"error":str(e)[:80]})
        print("verify (%d:%d) FAIL %s"%(u,v,str(e)[:80]), flush=True)

# ---- Part C: Nagao scan ----
PRS = [int(p) for p in prime_range(3,800)]
def nagao_of(u,v):
    try:
        E = fiber(u,v,False)
        alarm(30)
        Em = E.minimal_model()
        cancel_alarm()
        D = ZZ(Em.discriminant())
        apl = Em.aplist(800)
        s=0.0; n=0
        for p,a in zip(PRS, apl):
            if D % p != 0:
                s += -int(a)*mlog(p)/p; n+=1
        return float(s), int(n)
    except (AlarmInterrupt, Exception):
        cancel_alarm()
        return None, 0
@parallel(ncpus=7)
def scan(chunk):
    out=[]
    for (u,v) in chunk:
        s,n = nagao_of(u,v)
        if s is not None: out.append([int(u),int(v),s,n])
    return out
grid = [(1,v) for v in range(-12,12+1) if v!=0] + [(2,v) for v in range(-12,12+1) if v%2!=0] + [(3,v) for v in range(-12,12+1) if v%3!=0] + [(5,v) for v in range(-12,12+1) if v%5!=0]
chunks = [grid[i::14] for i in range(14)]
t0=time.time(); rowsC=[]
for (a,kw),res in scan(chunks):
    rowsC += res
    with open(CELLS,"a") as f:
        for r in res: f.write(json.dumps(r)+"\n")
rowsC.sort(key=lambda r:-r[2])
print("scan: %d fibers in %.0fs; top: %s"%(len(rowsC),time.time()-t0,[(r[0],r[1],round(r[2],1)) for r in rowsC[:8]]), flush=True)

# ---- Part D: excess hunt on top fibers ----
resD=[]; t0=time.time()
for r in rowsC[:10]:
    u,v = r[0],r[1]
    try:
        phi = fiber(u,v,True); E = phi.codomain()
        alarm(120)
        Em = E.minimal_model(); im = E.isomorphism_to(Em)
        cancel_alarm()
        Qm = [im(phi([p[0],p[1],1])) for p in pts[1:]] + [im(phi([P9[0],P9[1],1]))]
        found = []
        try: found = list(Em.point_search(10))
        except Exception: pass
        allpts = Qm + [P for P in found]
        try:
            sat, ind, reg = Em.saturation(allpts, max_prime=20)
            H = Em.height_pairing_matrix(sat, precision=100)
            ev = sorted([RR(e) for e in H.eigenvalues()])
            rk = sum(1 for e in ev if e>1e-8)
        except Exception as e:
            H = Em.height_pairing_matrix(allpts, precision=100)
            ev = sorted([RR(e) for e in H.eigenvalues()])
            rk = sum(1 for e in ev if e>1e-8)
        resD.append({"uv":[int(u),int(v)],"nagao":r[2],"n_found":len(found),"rank_lb":int(rk)})
        print("fiber (%d:%d) nagao=%.1f found=%d RANK>=%d (%.0fs)"%(u,v,r[2],len(found),rk,time.time()-t0), flush=True)
    except Exception as e:
        resD.append({"uv":[int(u),int(v)],"error":str(e)[:80]})
        print("fiber (%d:%d) FAIL %s"%(u,v,str(e)[:80]), flush=True)
    if time.time()-t0>900: break

best = max([d.get("rank_lb",0) for d in resD]+[0])
out = {"pts":[[int(a),int(b)] for a,b in pts],"ninth":[str(P9[0]),str(P9[1])],
       "config_tries":int(tried),"verify":ver,"n_scanned":len(rowsC),
       "top_scan":rowsC[:40],"hunt":resD,"best_rank_lb":int(best)}
json.dump(out, open(OUTJ,"w"), indent=1)
lines=["215 E8 pencil engine  pts=%s ninth=%s (tries=%d)"%(out["pts"],out["ninth"],tried),
       "verify: %s"%ver, "scanned %d fibers"%len(rowsC),
       "hunt results: %s"%[(d.get("uv"),d.get("rank_lb")) for d in resD],
       "BEST CERTIFIED RANK LOWER BOUND: %d"%best]
open(OUTT,"w").write("\n".join(lines)+"\n")
print("BEST RANK LB:", best, flush=True)
