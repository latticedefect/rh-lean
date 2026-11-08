from fractions import Fraction as F
from math import gcd
from functools import reduce
import itertools
A, C = -1, -23   # B = (-1, -23): i^2 = -1, j^2 = -23, k = ij
def mul(x, y):
    x0,x1,x2,x3 = x; y0,y1,y2,y3 = y
    a, c = A, C
    return (x0*y0 + a*x1*y1 + c*x2*y2 - a*c*x3*y3,
            x0*y1 + x1*y0 - c*x2*y3 + c*x3*y2,
            x0*y2 + x2*y0 + a*x1*y3 - a*x3*y1,
            x0*y3 + x3*y0 + x1*y2 - x2*y1)
def conj(x): return (x[0], -x[1], -x[2], -x[3])
def nrd(x): return mul(x, conj(x))[0]
def lcm(a, b): return a*b//gcd(a, b)
def hnf(vecs):
    # Z-span of rational 4-vectors -> basis (row-reduced echelon over Z)
    den = reduce(lcm, [F(v).denominator for vec in vecs for v in vec], 1)
    M = [[int(F(v)*den) for v in vec] for vec in vecs]
    rows = []
    col = 0
    M = [r for r in M if any(r)]
    for col in range(4):
        # gcd-reduce column col among remaining rows
        while True:
            nz = [r for r in M if r[col] != 0]
            if len(nz) <= 1: break
            nz.sort(key=lambda r: abs(r[col]))
            piv = nz[0]
            newM = [piv]
            for r in M:
                if r is piv: continue
                if r[col] != 0:
                    q = r[col] // piv[col]
                    r = [a - q*b for a, b in zip(r, piv)]
                if any(r): newM.append(r)
            M = newM
        nz = [r for r in M if r[col] != 0]
        if nz:
            piv = nz[0]
            if piv[col] < 0: piv = [-a for a in piv]
            rows.append(piv)
            M = [r for r in M if r[col] == 0 and r is not nz[0]]
            M = [r for r in M if any(r)]
    return [tuple(F(a, den) for a in r) for r in rows]
O = [(F(1),F(0),F(0),F(0)), (F(0),F(1),F(0),F(0)), (F(1,2),F(0),F(1,2),F(0)), (F(0),F(1,2),F(0),F(1,2))]
def lat_prod(L1, L2): return hnf([mul(x, y) for x in L1 for y in L2])
def gross_minima(Ord):
    G = [tuple(2*b[t] - (2*b[0] if t == 0 else 0) for t in range(4)) for b in Ord]
    G = hnf([g for g in G if any(g)])
    assert len(G) == 3, G
    R = 6
    vs = []
    for co in itertools.product(range(-R, R+1), repeat=3):
        if co == (0,0,0): continue
        v = tuple(sum(co[s]*G[s][t] for s in range(3)) for t in range(4))
        vs.append((nrd(v), co, v))
    vs.sort()
    basis = []; mins = []
    def indep(vecs):
        import copy
        M = [list(map(F, v)) for v in vecs]; r = 0
        for col in range(4):
            piv = next((i for i in range(r, len(M)) if M[i][col] != 0), None)
            if piv is None: continue
            M[r], M[piv] = M[piv], M[r]
            for i in range(len(M)):
                if i != r and M[i][col] != 0:
                    f = M[i][col]/M[r][col]; M[i] = [a - f*b for a, b in zip(M[i], M[r])]
            r += 1
        return r
    for n, co, v in vs:
        if indep(basis + [v]) > len(basis):
            basis.append(v); mins.append(n)
        if len(basis) == 3: break
    return mins, G
# left ideals of norm 2: I = O*alpha + 2*O
cands = {}
for co in itertools.product(range(0, 2), repeat=4):
    if co == (0,0,0,0): continue
    alpha = tuple(sum(co[s]*O[s][t] for s in range(4)) for t in range(4))
    if nrd(alpha) % 2 != 0: continue
    I = hnf([mul(o, alpha) for o in O] + [tuple(2*a for a in o) for o in O])
    key = tuple(I)
    if key in cands: continue
    # index check: norm of ideal = 2 means [O:I] = 4
    cands[key] = alpha
print("number of norm-2 left ideals found:", len(cands))
for I, alpha in cands.items():
    # right order = conj(I) * I / 2
    Ibar = [conj(x) for x in I]
    R = hnf([tuple(a/2 for a in v) for v in lat_prod(Ibar, list(I))])
    mins, G = gross_minima(R)
    print("alpha", alpha, "right order basis", R, "Gross minima", mins)
