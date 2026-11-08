from fractions import Fraction as F
from math import gcd
from functools import reduce
import itertools
P = 23
A, C = -1, -P
def mul(x, y):
    x0,x1,x2,x3 = x; y0,y1,y2,y3 = y; a, c = A, C
    return (x0*y0 + a*x1*y1 + c*x2*y2 - a*c*x3*y3,
            x0*y1 + x1*y0 - c*x2*y3 + c*x3*y2,
            x0*y2 + x2*y0 + a*x1*y3 - a*x3*y1,
            x0*y3 + x3*y0 + x1*y2 - x2*y1)
def conj(x): return (x[0], -x[1], -x[2], -x[3])
def nrd(x): return mul(x, conj(x))[0]
def bil(x, y): return (nrd(tuple(a+b for a,b in zip(x,y))) - nrd(x) - nrd(y))/2
def lcm(a, b): return a*b//gcd(a, b)
def hnf(vecs, n=4):
    den = reduce(lcm, [F(v).denominator for vec in vecs for v in vec], 1)
    M = [[int(F(v)*den) for v in vec] for vec in vecs]
    M = [r for r in M if any(r)]
    out = []
    for j in range(n):
        while True:
            nz = [i for i, r in enumerate(M) if r[j] != 0]
            if len(nz) <= 1: break
            i0 = min(nz, key=lambda i: abs(M[i][j]))
            for i in nz:
                if i != i0:
                    q = M[i][j] // M[i0][j]
                    M[i] = [a - q*b for a, b in zip(M[i], M[i0])]
        nz = [i for i, r in enumerate(M) if r[j] != 0]
        if not nz: continue
        piv = M.pop(nz[0])
        if piv[j] < 0: piv = [-a for a in piv]
        for k in range(len(out)):
            # reduce previous rows' entry in column j modulo pivot
            q = out[k][j] // piv[j]
            out[k] = [a - q*b for a, b in zip(out[k], piv)]
        out.append(piv)
        M = [r for r in M if any(r)]
    return tuple(tuple(F(a, den) for a in r) for r in out)
def lll(B, form, delta=F(3,4)):
    B = [list(b) for b in B]; n = len(B)
    def gs():
        Bs = []; mu = [[F(0)]*n for _ in range(n)]
        for i in range(n):
            v = list(B[i])
            for j in range(i):
                mu[i][j] = form(B[i], Bs[j]) / form(Bs[j], Bs[j])
                v = [a - mu[i][j]*b for a, b in zip(v, Bs[j])]
            Bs.append(v)
        return Bs, mu
    k = 1
    while k < n:
        Bs, mu = gs()
        for j in range(k-1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [a - q*b for a, b in zip(B[k], B[j])]
                Bs, mu = gs()
        if form(Bs[k], Bs[k]) >= (delta - mu[k][k-1]**2) * form(Bs[k-1], Bs[k-1]): k += 1
        else:
            B[k], B[k-1] = B[k-1], B[k]; k = max(k-1, 1)
    return [tuple(b) for b in B]
def succ_minima(G):
    G = lll(G, bil)
    vs = []
    R = 4
    for co in itertools.product(range(-R, R+1), repeat=3):
        if co == (0,0,0): continue
        v = tuple(sum(co[s]*G[s][t] for s in range(3)) for t in range(4))
        vs.append((nrd(v), v))
    vs.sort()
    basis = []; mins = []
    def rank(vecs):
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
    for n, v in vs:
        if rank(basis + [v]) > len(basis):
            basis.append(v); mins.append((n, v))
        if len(basis) == 3: break
    return mins, G
def gross(Ord):
    return hnf([tuple([F(0)] + [2*b[t] for t in (1,2,3)]) for b in Ord])
def det3(M):
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0]) + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
O = hnf([(F(1),F(0),F(0),F(0)), (F(0),F(1),F(0),F(0)), (F(1,2),F(0),F(1,2),F(0)), (F(0),F(1,2),F(0),F(1,2))])
print("O1728 HNF", O)
G0 = gross(O); print("Gross(O1728) minima", [m[0] for m in succ_minima(list(G0))[0]], "det", det3([[bil(x,y) for y in G0] for x in G0]))
ideals = {}
for co in itertools.product(range(0, 2), repeat=4):
    if co == (0,0,0,0): continue
    alpha = tuple(sum(co[s]*O[s][t] for s in range(4)) for t in range(4))
    if nrd(alpha) % 2 != 0: continue
    I = hnf([mul(o, alpha) for o in O] + [tuple(2*a for a in o) for o in O])
    ideals.setdefault(I, alpha)
print("distinct ideals O*alpha + 2O:", len(ideals))
for I, alpha in ideals.items():
    # index [O : I] via determinant ratio
    def det4(M):
        M = [list(r) for r in M]; d = F(1)
        for c in range(4):
            p = next((r for r in range(c, 4) if M[r][c] != 0), None)
            if p is None: return F(0)
            if p != c: M[c], M[p] = M[p], M[c]; d = -d
            d *= M[c][c]
            for r in range(c+1, 4):
                f = M[r][c]/M[c][c]; M[r] = [a - f*b for a, b in zip(M[r], M[c])]
        return d
    idx = abs(det4(I) / det4(O))
    Ibar = [conj(x) for x in I]
    R = hnf([tuple(a/2 for a in mul(x, y)) for x in Ibar for y in I])
    contains1 = True
    Gr = gross(R)
    mins, red = succ_minima(list(Gr))
    print("alpha", tuple(str(a) for a in alpha), "index", idx, "right order", [tuple(str(a) for a in r) for r in R],
          "Gross minima", [m[0] for m in mins], "det", det3([[bil(x,y) for y in Gr] for x in Gr]))
