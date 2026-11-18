# Helper for H4Fold.lean §6 (data, then a check): the 2160 vectors v of E8 with v^T E8 v = 4 in Bourbaki simple-root
# coordinates (Mathlib's CartanMatrix.E8), packed as sum (v_i + O) B^i; and, in plain integer arithmetic copied from the
# Lean (toSRE, foldZ, Q8.half, Q8.nrdRaw), the split of the shell by the icosian reduced norm.
from collections import Counter
Ab = matrix(ZZ, [[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
     [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]])
L = IntegralLattice(Ab)
sv = L.short_vectors(5)[4]
vs = set()
for v in sv:
    vs.add(tuple(int(x) for x in v)); vs.add(tuple(-int(x) for x in v))
vs = sorted(vs)
print("count:", len(vs), " all norm 4:", all(vector(ZZ,v)*Ab*vector(ZZ,v) == 4 for v in vs))
m = max(abs(x) for v in vs for x in v); print("max |coeff|:", m)
O = m; B = 2*m + 1
enc = lambda v: sum((v[i] + O) * B**i for i in range(8))
codes = sorted(enc(v) for v in vs)
print("B, O:", B, O, " max code < B^8:", max(codes) < B**8, " distinct:", len(set(codes)) == len(codes))
# Lean's maps, integer arithmetic only
srm2 = [[2,-2,0,0,0,0,0,0],[0,2,-2,0,0,0,0,0],[0,0,2,-2,0,0,0,0],[0,0,0,2,-2,0,0,0],[-1]*8,[0,0,0,0,0,2,2,0],
        [0,0,0,0,2,-2,0,0],[0,0,0,0,0,2,-2,0]]
nodeMap = [4,7,5,6,3,2,1,0]
def toSRE(v): return [sum(v[i]*srm2[nodeMap[i]][k] for i in range(8)) for k in range(8)]
def foldZ(w): return [(w[0]-w[4], w[0]+w[4]), (w[1]-w[5], w[2]+w[6]), (w[3]-w[7], w[1]+w[5]), (w[2]-w[6], w[3]+w[7])]
def ediv(a, b): return a // b if b > 0 else None   # Int./ in Lean 4 core is T-division? check below
def half(q): return [(int(a/2) if a % 2 == 0 else None, int(b/2) if b % 2 == 0 else None) for a, b in q]
def cm(x, y): return (x[0]*y[0] + x[1]*y[1], x[0]*y[1] + x[1]*y[0] + x[1]*y[1])
def nrdRaw(q):
    s = (0, 0)
    for x in q:
        c = cm(x, x); s = (s[0]+c[0], s[1]+c[1])
    return s
F = [foldZ(toSRE(v)) for v in vs]
print("all even:", all(a % 2 == 0 and b % 2 == 0 for q in F for a, b in q))
cnt = Counter(nrdRaw(half(q)) for q in F)
print("nrdRaw split:", sorted(cnt.items()))
print("nrdRaw.1 == 2*Qi for all:", all(nrdRaw(half(q))[0] == 8 for q in F))
open('shell2_codes.txt', 'w').write(",\n".join(", ".join(str(c) for c in codes[i:i+12]) for i in range(0, len(codes), 12)))
print("wrote", len(codes), "codes")
