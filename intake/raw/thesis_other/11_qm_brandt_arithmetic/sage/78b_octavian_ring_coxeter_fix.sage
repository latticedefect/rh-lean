from itertools import product as iproduct
LINES=[(1,2,4),(2,3,5),(3,4,6),(4,5,7),(5,6,1),(6,7,2),(7,1,3)]
def cyc(t):
    a,b,c=t; return {(a,b,c),(b,c,a),(c,a,b)}
POS=set(); NEG=set()
for L in LINES:
    for t in cyc(L): POS.add(t); NEG.add((t[1],t[0],t[2]))
def omul(x,y):
    z=[0]*8
    for i in range(8):
        if x[i]==0: continue
        for j in range(8):
            if y[j]==0: continue
            c=x[i]*y[j]
            if i==0: z[j]+=c
            elif j==0: z[i]+=c
            elif i==j: z[0]-=c
            else:
                for k in range(1,8):
                    if (i,j,k) in POS: z[k]+=c; break
                    if (i,j,k) in NEG: z[k]-=c; break
    return vector(QQ,z)
def N(x): return sum(c*c for c in x)
e=[vector(QQ,[1 if k==i else 0 for k in range(8)]) for i in range(8)]

kirmse=[]
for L in LINES:
    kirmse.append(frozenset((0,)+L))
    kirmse.append(frozenset(set(range(1,8))-set(L)))

def build(swap):
    """Coxeter fix: apply the transposition (0 swap) to every Kirmse support."""
    def sw(i):
        if swap==0: return i
        return swap if i==0 else (0 if i==swap else i)
    us=[]
    for i in range(8):
        for s in [1,-1]: us.append(s*e[i])
    for S in kirmse:
        supp=sorted(sw(i) for i in S)
        for sg in iproduct([1,-1],repeat=4):
            v=[0]*8
            for t,idx in enumerate(supp): v[idx]=QQ(sg[t])/2
            us.append(vector(QQ,v))
    return us

print("=== Coxeter's fix: swap e_0 with e_j, test full closure ===")
good=[]
for j in range(8):
    us=build(j)
    U=set(tuple(u) for u in us)
    if len(U)!=240: 
        print("  j=%d : %d distinct units -- skip" % (j,len(U))); continue
    fails=0
    for x in us:
        for y in us:
            if tuple(omul(x,y)) not in U:
                fails+=1
                break
        if fails: break
    print("  j=%d : 240 units, closed under multiplication : %s" % (j, fails==0))
    if fails==0: good.append(j)
print("  swaps giving a genuine octavian ring :", good)

if good:
    j=good[0]
    us=build(j)
    U=set(tuple(u) for u in us)
    # FULL closure, every pair
    bad=sum(1 for x in us for y in us if tuple(omul(x,y)) not in U)
    print()
    print("=== the octavian ring (swap j=%d) ===" % j)
    print("  240 units, ALL %d products checked, failures : %d" % (len(us)**2, bad))
    print("  all norm 1 :", all(N(u)==1 for u in us))
    L8=matrix(QQ,[list(u) for u in us]).hermite_form(include_zero_rows=False)
    G=L8*L8.transpose()
    print("  lattice rank :", L8.nrows(), "  det(Gram) :", G.det(), " -> unimodular:", G.det()==1)
    # the 240 units scaled to norm 2 are E_8 roots
    print("  scaled by sqrt2 the units have norm 2 : E_8 root system")
    save(us,'/tmp/octavians.sobj')
