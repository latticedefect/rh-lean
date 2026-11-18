# Quick test 4 (integers only): the fold on doubled SRE coordinates w = 2v, in the record's Q8 encoding
# (pairs (a, b) = (a + b phi)/2), against GoldenIcosian.roots = units ++ units.map mulPhi (Def_RH_Lattice_IcosianGroup).
import itertools
def foldZ(w):
    s = [w[k] + w[k+4] for k in range(4)]; d = [w[k] - w[k+4] for k in range(4)]
    return ((d[0], s[0]), (d[1], s[2]), (d[3], s[1]), (d[2], s[3]))
half = lambda q: tuple((a//2, b//2) for a, b in q)
twice = lambda q: tuple((2*a, 2*b) for a, b in q)
zero, one, hf, phiH, phiInvH = (0,0), (2,0), (1,0), (0,1), (-1,1)
neg = lambda z: (-z[0], -z[1])
sgn = lambda s, z: z if s else neg(z)
B = [True, False]
type1 = [(one,zero,zero,zero),(neg(one),zero,zero,zero),(zero,one,zero,zero),(zero,neg(one),zero,zero),
         (zero,zero,one,zero),(zero,zero,neg(one),zero),(zero,zero,zero,one),(zero,zero,zero,neg(one))]
type2 = [(sgn(a,hf),sgn(b,hf),sgn(c,hf),sgn(d,hf)) for a in B for b in B for c in B for d in B]
evenPerms = [[0,1,2,3],[0,2,3,1],[0,3,1,2],[1,0,3,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[2,3,0,1],[3,0,2,1],[3,1,0,2],[3,2,1,0]]
type3 = []
for sg in evenPerms:
    for s1 in B:
        for s2 in B:
            for s3 in B:
                vals = [zero, sgn(s1,hf), sgn(s2,phiInvH), sgn(s3,phiH)]
                type3.append(tuple(vals[i] for i in sg))
units = type1 + type2 + type3
mulPhi = lambda q: tuple((b, a+b) for a, b in q)
roots = units + [mulPhi(u) for u in units]
print("record roots:", len(roots), len(set(roots)))
sre = []
for i, j in itertools.combinations(range(8), 2):
    for a in (2,-2):
        for b in (2,-2):
            w = [0]*8; w[i] = a; w[j] = b; sre.append(tuple(w))
for s in itertools.product((1,-1), repeat=8):
    if sum(1 for x in s if x > 0) % 2 == 0: sre.append(tuple(s))
print("SRE doubled roots:", len(sre))
F = [foldZ(w) for w in sre]
print("all even (half.twice = id):", all(twice(half(q)) == q for q in F))
H = [half(q) for q in F]
print("half(foldZ) is a permutation of record roots:", sorted(H) == sorted(roots))
print("e8norm(foldZ w) == 2|w|^2:", all(sum(a*a+b*b for a,b in foldZ(w)) == 2*sum(x*x for x in w) for w in sre))
