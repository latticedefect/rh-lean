# Certificate generator for IcosianGroup.lean (run with /usr/bin/python3; output pasted into the Lean file).
# Replicates GoldenIcosian.units (same order), BFS words from the identity using two generators.
from itertools import product
def cm(x,y): return (x[0]*y[0]+x[1]*y[1], x[0]*y[1]+x[1]*y[0]+x[1]*y[1])
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def neg(x): return (-x[0],-x[1])
def mulRaw(p,q):
    c=lambda i,j: cm(p[i],q[j])
    x0=sub(sub(sub(c(0,0),c(1,1)),c(2,2)),c(3,3))
    x1=sub(add(add(c(0,1),c(1,0)),c(2,3)),c(3,2))
    x2=add(add(sub(c(0,2),c(1,3)),c(2,0)),c(3,1))
    x3=sub(add(add(c(0,3),c(1,2)),c(3,0)),c(2,1))
    return (x0,x1,x2,x3)
def halfq(r): return tuple((z[0]//2,z[1]//2) for z in r)
def twice(r): return tuple((2*z[0],2*z[1]) for z in r)
zero=(0,0); one=(2,0); hf=(1,0); phiH=(0,1); phiInvH=(-1,1)
sgn=lambda s,z: z if s else neg(z)
bools=[True,False]
type1=[(one,zero,zero,zero),(neg(one),zero,zero,zero),(zero,one,zero,zero),(zero,neg(one),zero,zero),
       (zero,zero,one,zero),(zero,zero,neg(one),zero),(zero,zero,zero,one),(zero,zero,zero,neg(one))]
type2=[(sgn(a,hf),sgn(b,hf),sgn(c,hf),sgn(d,hf)) for a in bools for b in bools for c in bools for d in bools]
evenPerms=[[0,1,2,3],[0,2,3,1],[0,3,1,2],[1,0,3,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[2,3,0,1],[3,0,2,1],[3,1,0,2],[3,2,1,0]]
type3=[]
for s in evenPerms:
    for s1 in bools:
        for s2 in bools:
            for s3 in bools:
                vals=[zero,sgn(s1,hf),sgn(s2,phiInvH),sgn(s3,phiH)]
                type3.append(tuple(vals[i] for i in s))
units=type1+type2+type3
assert len(units)==120 and len(set(units))==120
U=set(units)
idn=(one,zero,zero,zero)
def mul(p,q):
    r=mulRaw(p,q); h=halfq(r); assert twice(h)==r; return h
# choose generators: find a pair generating all 120
import random
random.seed(1)
def gen_group(gens):
    seen={idn:[]}; frontier=[idn]
    while frontier:
        nxt=[]
        for u in frontier:
            for i,g in enumerate(gens):
                v=mul(g,u)
                if v not in seen:
                    seen[v]=[i]+seen[u]; nxt.append(v)   # word: g_i applied after word(u): foldr => i :: word(u)
        frontier=nxt
    return seen
best=None
for a in units:
    for b in units:
        s=gen_group([a,b])
        if len(s)==120:
            ml=max(len(w) for w in s.values())
            if best is None or ml<best[0]: best=(ml,a,b,s)
    if best and best[0]<=8: break
ml,a,b,s=best
print("maxlen",ml)
def show(z): return "(%d, %d)"%z
def showq(q): return "⟨"+", ".join(show(z) for z in q)+"⟩"
print("gens:",showq(a),showq(b))
print("idx", units.index(a), units.index(b))
words=[s[u] for u in units]
print("words:", "[" + ", ".join("["+", ".join(map(str,w))+"]" for w in words) + "]")
