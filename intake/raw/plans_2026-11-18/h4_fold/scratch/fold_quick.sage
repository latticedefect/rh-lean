# Quick test (CLAUDE.md "Try it first"): Moxness, "The 3D Visualization of E8 using an H4 Folding Matrix" (2014),
# literature/papers/E8toH4fold.pdf, eqs. (1), (5), (6), (7) and the fold claim (Sec. I, VI).  Exact in Q(sqrt5).
# Run: sage fold_quick.sage
import itertools
K.<r5> = QuadraticField(5)
P = (1 + r5)/2      # Phi
p = (r5 - 1)/2      # phi = 1/Phi
H = matrix(K, [[P,0,0,0, p^2,0,0,0],
               [0,p,1,0, 0,-p,1,0],
               [0,1,0,p, 0,1,0,-p],
               [0,0,p,1, 0,0,-p,1],
               [p^2,0,0,0, P,0,0,0],
               [0,-p,1,0, 0,p,1,0],
               [0,1,0,-p, 0,1,0,p],
               [0,0,-p,1, 0,0,p,1]])
print("symmetric:", H == H.T)
print("det:", H.det(), "| 256 phi^4 =", 256*p^4, "| (4phi)^3 (Phi^2 - phi^4) =", (4*p)^3*(P^2-p^4))
print("charpoly factors:", H.charpoly().factor())
E = matrix(K, [[0,-1,1,0,0,-1,1,0],[0,0,0,1,0,0,0,1],[0,1,1,0,0,1,1,0],[1,0,0,0,1,0,0,0],
               [0,0,1,-1,0,0,-1,1],[0,0,-1,-1,0,0,1,1],[0,-1,0,0,0,1,0,0],[-1,0,0,0,1,0,0,0]])
D = diagonal_matrix(K, [-2,2,2,2,-2*p,2*p,2*p,2*p])
print("paper (6) as printed: H == E^T D (E^T)^-1 ?", E.transpose()*D*(E.transpose()).inverse() == H)
print("columns of E eigenvectors? H E == E D ?", H*E == E*D)
print("rows of E eigenvectors?    E H == D E ?", E*H == D*E)
for i in range(8):
    v = E.column(i); w = H*v
    print("  col", i+1, ": H v =", [w[j]/v[j] for j in range(8) if v[j]!=0][:1], " eigen?", any(w == c*v for c in [-2,2,-2*p,2*p]))
print("H^2:"); print(H*H)
A = H[:4,:4]; B = H[:4,4:]
print("block form H = [[A,B],[B,A]]:", H == block_matrix([[A,B],[B,A]], subdivide=False))
# E8 roots, SRE: D8 integer roots and (+-1/2)^8 with an even number of plus signs
roots = []
for i,j in itertools.combinations(range(8),2):
    for a in (1,-1):
        for b in (1,-1):
            v=[0]*8; v[i]=a; v[j]=b; roots.append(vector(K,v))
for s in itertools.product((1,-1),repeat=8):
    if sum(1 for x in s if x>0) % 2 == 0: roots.append(vector(K,[x/2 for x in s]))
print("roots:", len(roots), " all norm 2:", all(v*v==2 for v in roots))
srm = matrix(K,[[1,-1,0,0,0,0,0,0],[0,1,-1,0,0,0,0,0],[0,0,1,-1,0,0,0,0],[0,0,0,1,-1,0,0,0],
                [-1/2]*8,[0,0,0,0,0,1,1,0],[0,0,0,0,1,-1,0,0],[0,0,0,0,0,1,-1,0]])
print("Cartan = srm srm^T:"); print(srm*srm.transpose())
print("simple roots are roots:", all(srm.row(i) in roots for i in range(8)))
top = H[:4,:]
imgs = [top*v for v in roots]
from collections import Counter
nc = Counter(w*w for w in imgs); print("squared lengths of rows 1-4 images:", dict(nc))
ks = sorted(nc, key=lambda x: RR(x)); 
if len(ks)==2: print("ratio:", ks[1]/ks[0], "| Phi^2 =", P^2)
print("distinct images:", len(set(tuple(w) for w in imgs)))
cell = set()
for i in range(4):
    for a in (1,-1):
        v=[K(0)]*4; v[i]=K(a); cell.add(tuple(v))
for s in itertools.product((1,-1),repeat=4): cell.add(tuple(K(x)/2 for x in s))
ev = [q for q in itertools.permutations(range(4)) if sum(1 for i in range(4) for j in range(i+1,4) if q[i]>q[j])%2==0]
for q in ev:
    for s in itertools.product((1,-1),repeat=3):
        base=[s[0]*P/2, s[1]*K(1)/2, s[2]*p/2, K(0)]
        cell.add(tuple(base[q[k]] for k in range(4)))
print("600-cell (standard coordinates):", len(cell))
for k in ks:
    shell = [w for w in imgs if w*w==k]
    found = None
    for c in [K(1), K(2), P, p, 2*P, 2*p, P^2, p^2, 2*P^2, 2*p^2]:
        if set(tuple(x/c for x in w) for w in shell) == cell: found = c; break
    print(" shell |w|^2 =", k, "(", len(shell), "vectors ): = c * 600-cell with c =", found)
# compare with the inner shell / outer shell of the record's orthogonal projector: lengths 1 +- sqrt5/5 (two_shells)
# internal part: rows 5-8
bot = H[4:,:]
pairs = Counter((top*v*(top*v), bot*v*(bot*v)) for v in roots); print("(|top|^2, |bottom|^2) pairs:", dict(pairs))
