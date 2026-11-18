# Quick test 2: are the two shells of Moxness's fold 600-cells?  Intrinsic test (inner-product distribution and
# 12-neighbour graph) plus coordinate-permutation/sign search against the standard 600-cell (even and odd permutations).
import itertools
from collections import Counter
K.<r5> = QuadraticField(5); P = (1+r5)/2; p = (r5-1)/2
H = matrix(K, [[P,0,0,0,p^2,0,0,0],[0,p,1,0,0,-p,1,0],[0,1,0,p,0,1,0,-p],[0,0,p,1,0,0,-p,1],
               [p^2,0,0,0,P,0,0,0],[0,-p,1,0,0,p,1,0],[0,1,0,-p,0,1,0,p],[0,0,-p,1,0,0,p,1]])
roots=[]
for i,j in itertools.combinations(range(8),2):
    for a in (1,-1):
        for b in (1,-1):
            v=[0]*8; v[i]=a; v[j]=b; roots.append(vector(K,v))
for s in itertools.product((1,-1),repeat=8):
    if sum(1 for x in s if x>0)%2==0: roots.append(vector(K,[x/2 for x in s]))
top = H[:4,:]
A = H[:4,:4]; B = H[:4,4:]
print("(A+B)/2 =", ((A+B)/2).rows(), " (A-B)/(2 phi) =", ((A-B)/(2*p)).rows())
imgs=[top*v for v in roots]
def cell(parity):
    c=set()
    for i in range(4):
        for a in (1,-1):
            v=[K(0)]*4; v[i]=K(a); c.add(tuple(v))
    for s in itertools.product((1,-1),repeat=4): c.add(tuple(K(x)/2 for x in s))
    perms=[q for q in itertools.permutations(range(4)) if sum(1 for i in range(4) for j in range(i+1,4) if q[i]>q[j])%2==parity]
    for q in perms:
        for s in itertools.product((1,-1),repeat=3):
            b=[s[0]*P/2, s[1]*K(1)/2, s[2]*p/2, K(0)]; c.add(tuple(b[q[k]] for k in range(4)))
    return c
C0, C1 = cell(0), cell(1)
for rad2, rad in [(K(4), K(2)), (6-2*r5, 2*p)]:
    sh = [w/rad for w in imgs if w*w==rad2]
    dist = Counter(sh[0]*w for w in sh)
    print("shell radius", rad, ": size", len(sh), " inner products of one vertex with all:", sorted(dist.items(), key=lambda t: -RR(t[0])))
    alld = all(Counter(u*w for w in sh) == dist for u in sh); print("   same distribution at every vertex:", alld)
    S = set(tuple(w) for w in sh)
    hit = []
    for q in itertools.permutations(range(4)):
        for sg in itertools.product((1,-1),repeat=4):
            T = set(tuple(sg[k]*w[q[k]] for k in range(4)) for w in sh)
            if T == C0: hit.append(("even", q, sg))
            if T == C1: hit.append(("odd", q, sg))
    print("   signed coordinate permutations onto the standard 600-cell:", len(hit), hit[:3])
    # closed under quaternion multiplication (a group of unit quaternions)?
    Q.<i,j,k> = QuaternionAlgebra(K, -1, -1)
    qs = set(Q(list(w)) for w in sh)
    closed = all(a*b in qs for a in list(qs)[:12] for b in qs)
    print("   closed under quaternion product (first 12 x all):", closed)
