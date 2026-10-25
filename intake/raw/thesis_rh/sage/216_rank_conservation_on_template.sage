"""
216_rank_conservation_on_template.sage  (2026-08-23)

The conservation law MW rank + fiber degeneracy = 8 on the cubic-pencil
template, measured. Configs with k deliberate disjoint collinear triples
(k = 0,1,2), all other generality conditions enforced; per config: Gram
rank of the 8 base sections at a fiber, and existence of the reducible
member (line * conic) for each broken triple.
"""
import json, os, time, itertools, random
random.seed(int(216))
os.makedirs("_out", exist_ok=True)
R = PolynomialRing(QQ,'x,y,z'); x,y,z = R.gens()
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
cm = [x^2,x*y,x*z,y^2,y*z,z^2]
def collinear_triples(P):
    out=[]
    for i,j,k in itertools.combinations(range(len(P)),3):
        a,b,c = P[i],P[j],P[k]
        if matrix(QQ,[[a[0],a[1],1],[b[0],b[1],1],[c[0],c[1],1]]).det()==0: out.append((i,j,k))
    return out
def no6conic(P):
    for six in itertools.combinations(P,6):
        if matrix(QQ,[[m(p[0],p[1],1) for m in cm] for p in six]).rank()<6: return False
    return True
def no_sing(pts9):
    for i,P in enumerate(pts9):
        rows=[[m(Q[0],Q[1],1) for m in mons] for j,Q in enumerate(pts9) if j!=i]
        rows += [[m.derivative(x)(P[0],P[1],1) for m in mons],
                 [m.derivative(y)(P[0],P[1],1) for m in mons],
                 [m(P[0],P[1],1) for m in mons]]
        if matrix(QQ,rows).rank()<10: return False
    return True
def build(ptset):
    M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in ptset])
    K = M.right_kernel().basis()
    if len(K)!=2: return None
    F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
    Ra = PolynomialRing(QQ,'X,Y'); X,Y = Ra.gens()
    try: V = Ra.ideal(F(X,Y,1),G(X,Y,1)).variety(QQ)
    except Exception: return None
    if len(V)!=9: return None
    base=[(QQ(v[X]),QQ(v[Y])) for v in V]
    ninth=[p for p in base if tuple(p) not in set(map(tuple,ptset))]
    if len(ninth)!=1: return None
    return F,G,ninth[0]
def sample(k):
    from collections import Counter
    rej = Counter(); tries = 0
    while True:
        tries += 1
        if tries % 100 == 0: print("  k=%d try %d rej=%s"%(k,tries,dict(rej)), flush=True)
        P = random.sample([(a,b) for a in range(-9,10) for b in range(-9,10)],8)
        if k>=1:
            d0 = (P[1][0]-P[0][0], P[1][1]-P[0][1]); m2 = random.choice([2,3,-1,-2])
            P[2] = (P[0][0]+m2*d0[0], P[0][1]+m2*d0[1])
        if k>=2:
            d1 = (P[4][0]-P[3][0], P[4][1]-P[3][1]); m5 = random.choice([2,3,-1,-2])
            P[5] = (P[3][0]+m5*d1[0], P[3][1]+m5*d1[1])
        if len(set(map(tuple,P)))<8: rej["dup"]+=1; continue
        trips = collinear_triples(P)
        want = ([(0,1,2)] if k>=1 else []) + ([(3,4,5)] if k>=2 else [])
        if sorted(trips)!=sorted(want): rej["triples8"]+=1; continue
        wl_tri = ([{0,1,2}] if k>=1 else []) + ([{3,4,5}] if k>=2 else [])
        wl_con8 = set()
        if k>=2: wl_con8.add(frozenset({0,1,2,3,4,5}))
        bad=False
        import itertools as _it
        for six in _it.combinations(range(8),6):
            if matrix(QQ,[[m(P[i][0],P[i][1],1) for m in cm] for i in six]).rank()<6:
                if frozenset(six) not in wl_con8: bad=True; break
        if bad: rej["conic8"]+=1; continue
        M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in P])
        K = M.right_kernel().basis()
        if len(K)!=2: rej["pencil_dim"]+=1; continue
        F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
        Ra = PolynomialRing(QQ,"X,Y"); X,Y = Ra.gens()
        try: V = Ra.ideal(F(X,Y,1),G(X,Y,1)).variety(QQ)
        except Exception: rej["variety_err"]+=1; continue
        if len(V)!=9: rej["variety_n%d"%len(V)]+=1; continue
        base=[(QQ(v[X]),QQ(v[Y])) for v in V]
        ninth=[p for p in base if tuple(p) not in set(map(tuple,P))]
        if len(ninth)!=1: rej["ninth"]+=1; continue
        P9 = ninth[0]
        nine = P+[P9]
        want9 = list(want) + ([(6,7,8)] if k>=2 else [])
        if sorted(collinear_triples(nine))!=sorted(want9): rej["triples9"]+=1; continue
        wl_con9 = set()
        if k>=1: wl_con9.add(frozenset({3,4,5,6,7,8}))
        if k>=2: wl_con9 |= {frozenset({0,1,2,3,4,5}), frozenset({0,1,2,6,7,8}), frozenset({3,4,5,6,7,8})}
        bad=False
        for six in _it.combinations(range(9),6):
            if matrix(QQ,[[m(nine[i][0],nine[i][1],1) for m in cm] for i in six]).rank()<6:
                if frozenset(six) not in wl_con9: bad=True; break
        if bad: rej["conic9"]+=1; continue
        if not no_sing(nine): rej["sing"]+=1; continue
        print("  k=%d ACCEPTED at try %d rej=%s"%(k,tries,dict(rej)), flush=True)
        return P,P9,F,G
def gram_rank(P,P9,F,G,u,v):
    phi = EllipticCurve_from_cubic(u*F+v*G,[P[0][0],P[0][1],1],morphism=True)
    E = phi.codomain()
    Qs = [phi([p[0],p[1],1]) for p in P[1:]] + [phi([P9[0],P9[1],1])]
    H = E.height_pairing_matrix(Qs,precision=120)
    ev = sorted([RR(e) for e in H.eigenvalues()])
    return sum(1 for e in ev if e>1e-10), float(RR(ev[-1]))
def reducible_member(F,G,A,B):
    # does some member contain the line through A,B?  parametrize line, restrict F,G, check proportional
    T = PolynomialRing(QQ,'s').gen()
    lx = A[0]+T*(B[0]-A[0]); ly = A[1]+T*(B[1]-A[1])
    f = F(lx,ly,1); g = G(lx,ly,1)
    M = matrix(QQ,[[f[i] for i in range(4)],[g[i] for i in range(4)]])
    return M.rank()==1   # proportional restrictions <=> exists u,v with L | uF+vG
out={"cases":[]}
for k in [1,2]:   # k=0 = receipt 215's verified config
    t0=time.time()
    P,P9,F,G = sample(k)
    rk,evmax = gram_rank(P,P9,F,G,1,1)
    red=[]
    if k>=1: red.append(bool(reducible_member(F,G,P[0],P[1])))
    if k>=2: red.append(bool(reducible_member(F,G,P[3],P[4])))
    row={"k":int(k),"pts":[[int(a),int(b)] for a,b in P],"gram_rank":int(rk),
         "predicted":int(8-k),"pass":bool(rk==8-k),"reducible_member_exists":red,
         "secs":round(time.time()-t0,1)}
    out["cases"].append(row)
    print("k=%d: gram_rank=%d predicted=%d PASS=%s reducible=%s (%.0fs)"%(k,rk,8-k,rk==8-k,red,time.time()-t0), flush=True)
def _conv(o):
    try:
        return int(o) if o in ZZ else float(o)
    except Exception:
        return float(o)
json.dump(out, open("_out/216_rank_conservation_on_template.json","w"), indent=1, default=_conv)
open("_out/216_rank_conservation_on_template.txt","w").write("\n".join(
  ["216 rank conservation on the template: MW + degeneracy = 8"]+
  ["k=%d gram_rank=%d predicted=%d pass=%s reducible=%s"%(c["k"],c["gram_rank"],c["predicted"],c["pass"],c["reducible_member_exists"]) for c in out["cases"]])+"\n")
print("DONE", flush=True)
