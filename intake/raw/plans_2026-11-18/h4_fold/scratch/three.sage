# Quick test 5 (Tom: "its the code and the 9th eignvalue adn the countring functions vs heck adn L functions", "look at all 3").
# (1) counting: E8's r(n) = 240 sigma3(n) (Hecke T2 eigenvalue 9) split through Moxness's fold into icosian norms nu, against
#     Moody-Weiss r_I(nu) = 120 sum_{b | nu} N b (Hecke eigenvalue 1 + N p; L = zeta_K(s) zeta_K(s-1), zeta_K = zeta L(chi5)).
# (2) the 9th bit: Moxness's 2^8 - 16 = 240 and 2^9 - 32 = 480; the 480 octonion tables (30 Fano labellings x 16 masks) by test.
# (3) affine E8's 9th node: eigenvalues of the 9-node McKay graph against 2 Re q on the 600-cell (= the fold's shells).
import itertools
from collections import Counter, defaultdict
K.<r5> = QuadraticField(5); P=(1+r5)/2; p=(r5-1)/2; OK = K.ring_of_integers()
# ---- (1) ----
A = CartanMatrix(['E',8]); Ab = matrix(ZZ, [[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
     [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]])
srm = matrix(QQ,[[1,-1,0,0,0,0,0,0],[0,1,-1,0,0,0,0,0],[0,0,1,-1,0,0,0,0],[0,0,0,1,-1,0,0,0],
                 [-1/2]*8,[0,0,0,0,0,1,1,0],[0,0,0,0,1,-1,0,0],[0,0,0,0,0,1,-1,0]])
pi=[4,7,5,6,3,2,1,0]; S = matrix(QQ,[srm.row(pi[i]) for i in range(8)]); assert S*S.transpose()==Ab
L = IntegralLattice(Ab)
sv = L.short_vectors(9)          # sv[k] = vectors of norm k, one of each pair +-v
def fold(v):                      # v in simple-root coords -> icosian quaternion (phi/2) top(x), x = S^T v (SRE)
    x = S.transpose()*vector(QQ, list(v)); w = 2*x
    s = [w[k]+w[k+4] for k in range(4)]; d = [w[k]-w[k+4] for k in range(4)]
    pr = [(d[0],s[0]),(d[1],s[2]),(d[3],s[1]),(d[2],s[3])]
    return [ (K(a)+K(b)*P)/4 for a,b in pr ]   # half of foldZ, as elements of K: the icosian
def nrd(q): return sum(c^2 for c in q)
def sigma1(nu):
    F = K.ideal(nu).factor(); return prod(sum(Pp.norm()**t for t in range(e+1)) for Pp, e in F)
for n in range(1,5):
    vs = []
    for v in sv[2*n]: vs.append(v); vs.append(-v)
    vs = list(set(tuple(v) for v in vs))
    cnt = Counter(nrd(fold(v)) for v in vs)
    print(f"E8 norm 2*{n}: {len(vs)} vectors (240 sigma3 = {240*sigma(n,3)}); icosian norms nu:")
    tot = 0
    for nu, c in sorted(cnt.items(), key=lambda t: RR(t[0])):
        mw = 120*sigma1(nu); tot += c
        print(f"   nu = {nu} (N = {nu.norm()}, Tr(nu/(1+phi^2)... ) ): count {c}, Moody-Weiss 120 sigma1 = {mw}, equal: {c==mw}")
    # twisted trace: which linear functional of nu gives n?
    lam = [ (nu, n) for nu in cnt ]
    print("   trace check  n = Tr(nu * 2/(5+sqrt5)):", set(( (2*nu/(5+r5)).trace()) for nu in cnt))
print("Hecke: T2 eigenvalue of E4 = sigma3(2) =", sigma(2,3), "; icosian Hecke at inert (2): 1 + N(2) =", 1+K.ideal(2).norm(),
      "; at (sqrt5): ", 1+K.ideal(r5).norm(), "; at a prime over 11:", 1+K.primes_above(11)[0].norm())
print("L-function: sum_nu r_I(nu) N(nu)^-s over ideals = 120 zeta_K(s) zeta_K(s-1); zeta_K = zeta L(chi5): chi5 values",
      [kronecker(n,5) for n in range(1,11)])
# ---- (2) ----
print("Pascal row 9:", [binomial(8,k) for k in range(9)], " 256 - (8+8) =", 256-16, "; 512 - 32 =", 512-32)
fpi = [[(1,2,3),(1,4,5),(1,6,7),(2,4,6),(2,5,7),(3,4,7),(3,5,6)],[(1,2,3),(1,4,5),(1,6,7),(2,4,7),(2,5,6),(3,4,6),(3,5,7)],
[(1,2,3),(1,4,6),(1,5,7),(2,4,5),(2,6,7),(3,4,7),(3,5,6)],[(1,2,3),(1,4,6),(1,5,7),(2,4,7),(2,5,6),(3,4,5),(3,6,7)],
[(1,2,3),(1,4,7),(1,5,6),(2,4,5),(2,6,7),(3,4,6),(3,5,7)],[(1,2,3),(1,4,7),(1,5,6),(2,4,6),(2,5,7),(3,4,5),(3,6,7)],
[(1,2,4),(1,3,5),(1,6,7),(2,3,6),(2,5,7),(3,4,7),(4,5,6)],[(1,2,4),(1,3,5),(1,6,7),(2,3,7),(2,5,6),(3,4,6),(4,5,7)],
[(1,2,4),(1,3,6),(1,5,7),(2,3,5),(2,6,7),(3,4,7),(4,5,6)],[(1,2,4),(1,3,6),(1,5,7),(2,3,7),(2,5,6),(3,4,5),(4,6,7)],
[(1,2,4),(1,3,7),(1,5,6),(2,3,5),(2,6,7),(3,4,6),(4,5,7)],[(1,2,4),(1,3,7),(1,5,6),(2,3,6),(2,5,7),(3,4,5),(4,6,7)],
[(1,2,5),(1,3,4),(1,6,7),(2,3,6),(2,4,7),(3,5,7),(4,5,6)],[(1,2,5),(1,3,4),(1,6,7),(2,3,7),(2,4,6),(3,5,6),(4,5,7)],
[(1,2,5),(1,3,6),(1,4,7),(2,3,4),(2,6,7),(3,5,7),(4,5,6)],[(1,2,5),(1,3,6),(1,4,7),(2,3,7),(2,4,6),(3,4,5),(5,6,7)],
[(1,2,5),(1,3,7),(1,4,6),(2,3,4),(2,6,7),(3,5,6),(4,5,7)],[(1,2,5),(1,3,7),(1,4,6),(2,3,6),(2,4,7),(3,4,5),(5,6,7)],
[(1,2,6),(1,3,4),(1,5,7),(2,3,5),(2,4,7),(3,6,7),(4,5,6)],[(1,2,6),(1,3,4),(1,5,7),(2,3,7),(2,4,5),(3,5,6),(4,6,7)],
[(1,2,6),(1,3,5),(1,4,7),(2,3,4),(2,5,7),(3,6,7),(4,5,6)],[(1,2,6),(1,3,5),(1,4,7),(2,3,7),(2,4,5),(3,4,6),(5,6,7)],
[(1,2,6),(1,3,7),(1,4,5),(2,3,4),(2,5,7),(3,5,6),(4,6,7)],[(1,2,6),(1,3,7),(1,4,5),(2,3,5),(2,4,7),(3,4,6),(5,6,7)],
[(1,2,7),(1,3,4),(1,5,6),(2,3,5),(2,4,6),(3,6,7),(4,5,7)],[(1,2,7),(1,3,4),(1,5,6),(2,3,6),(2,4,5),(3,5,7),(4,6,7)],
[(1,2,7),(1,3,5),(1,4,6),(2,3,4),(2,5,6),(3,6,7),(4,5,7)],[(1,2,7),(1,3,5),(1,4,6),(2,3,6),(2,4,5),(3,4,7),(5,6,7)],
[(1,2,7),(1,3,6),(1,4,5),(2,3,4),(2,5,6),(3,5,7),(4,6,7)],[(1,2,7),(1,3,6),(1,4,5),(2,3,5),(2,4,6),(3,4,7),(5,6,7)]]
def isFano(T):
    pairs = Counter(frozenset(q) for t in T for q in itertools.combinations(t,2)); return len(pairs)==21 and set(pairs.values())=={1}
print("paper's (16): 30 lists, all Fano planes:", len(fpi), all(isFano(T) for T in fpi), " distinct:", len(set(frozenset(map(frozenset,T)) for T in fpi)))
allF = set()
for perm in Permutations(7):
    base = [(1,2,4),(2,3,5),(3,4,6),(4,5,7),(5,6,1),(6,7,2),(7,1,3)]
    allF.add(frozenset(frozenset(perm[i-1] for i in t) for t in base))
print("Fano planes on 7 labelled points:", len(allF), "= 7!/168 =", factorial(7)/168)
def table(T, mask):
    m = {}
    for idx,(a,b,c) in enumerate(T):
        if (mask>>idx)&1: b,c = c,b
        for (x,y,z) in [(a,b,c),(b,c,a),(c,a,b)]:
            m[(x,y)] = (1,z); m[(y,x)] = (-1,z)
    return m
def mul(m, u, v):     # u, v dicts index->coef, index 0 = 1
    r = defaultdict(int)
    for i,a in u.items():
        for j,b in v.items():
            if i==0: r[j]+=a*b
            elif j==0: r[i]+=a*b
            elif i==j: r[0]-=a*b
            else:
                s,k = m[(i,j)]; r[k]+=s*a*b
    return {k:c for k,c in r.items() if c}
def alternative(m):
    E = [{i:1} for i in range(8)]
    for x in range(1,8):
        for y in range(1,8):
            for z in range(1,8):
                ex, ey, ez = E[x], E[y], E[z]
                xy_z = mul(m, mul(m,ex,ey), ez); x_yz = mul(m, ex, mul(m,ey,ez))
                yx_z = mul(m, mul(m,ey,ex), ez); y_xz = mul(m, ey, mul(m,ex,ez))
                # left alternative, polarized: (x,y,z) + (y,x,z) = 0
                a1 = defaultdict(int)
                for d,sg in [(xy_z,1),(x_yz,-1),(yx_z,1),(y_xz,-1)]:
                    for k,c in d.items(): a1[k]+=sg*c
                if any(a1.values()): return False
                xz_y = mul(m, mul(m,ex,ez), ey); x_zy = mul(m, ex, mul(m,ez,ey))   # (x,z,y) + (x,y,z) = 0 right-polarized
                a2 = defaultdict(int)
                for d,sg in [(xy_z,1),(x_yz,-1),(xz_y,1),(x_zy,-1)]:
                    for k,c in d.items(): a2[k]+=sg*c
                if any(a2.values()): return False
    return True
good = Counter()
for i,T in enumerate(fpi):
    for mask in range(128):
        if alternative(table(T,mask)): good[i]+=1
print("alternative (octonion) tables among 30 x 128 = 3840 signed Fano tables:", sum(good.values()), " per Fano plane:", set(good.values()))
# ---- (3) ----
# affine E8 (9 nodes): chain 0-1-2-3-4-5-6-7 with 8 attached to node 5 (marks 1,2,3,4,5,6,4,2,3)
Aff = matrix(ZZ,9,9)
for a,b in [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(5,8)]: Aff[a,b]=Aff[b,a]=1
marks = vector(ZZ,[1,2,3,4,5,6,4,2,3])
print("affine E8: (2 - A) marks == 0:", (2-Aff)*marks == 0, " sum marks^2 =", sum(m^2 for m in marks))
ev = Aff.charpoly().roots(QQbar); print("McKay adjacency eigenvalues:", sorted([RR(e) for e,mlt in ev], reverse=True), " charpoly:", Aff.charpoly().factor())
units = []
Z = lambda a,b: (K(a)+K(b)*P)/2
for i in range(4):
    for sg in (1,-1):
        v=[K(0)]*4; v[i]=K(sg); units.append(v)
for s in itertools.product((1,-1),repeat=4): units.append([K(x)/2 for x in s])
evenPerms=[[0,1,2,3],[0,2,3,1],[0,3,1,2],[1,0,3,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[2,3,0,1],[3,0,2,1],[3,1,0,2],[3,2,1,0]]
for sig in evenPerms:
    for s1,s2,s3 in itertools.product((1,-1),repeat=3):
        vals=[K(0), s1*K(1)/2, s2*p/2, s3*P/2]; units.append([vals[i] for i in sig])
re = Counter(2*u[0] for u in units); print("2 Re q on the 120 units (the fold's shells):", sorted(re.items(), key=lambda t:-RR(t[0])))
print("  = the 9 McKay eigenvalues?", sorted(set(RR(x) for x in re)) == sorted(set(RR(e) for e,m in ev)))
# character table of 2I from the units: classes by Re, McKay columns as eigenvectors
Q.<i,j,k> = QuaternionAlgebra(K,-1,-1)
G = [Q(u) for u in units]
idx = {g:n for n,g in enumerate(G)}
perm = [ [idx[g*h] for h in G] for g in G ]
PG = PermutationGroup([Permutation([x+1 for x in perm[n]]) for n in range(len(G)) if G[n] in (Q([1,1,1,1])/2, Q([0,1/2,p/2,P/2]))])
print("2I as permutation group: order", PG.order(), " classes", len(PG.conjugacy_classes_representatives()))
ct = PG.character_table(); print("irrep degrees:", sorted(ct.column(0)))
