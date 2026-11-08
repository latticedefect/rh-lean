from fractions import Fraction as F
import itertools, math
p = 23
# Gross norm forms (integer coords)
Q1728 = lambda b, c, d: (2*b + d)**2 + p*(c*c + d*d)
Q0 = lambda b, c, d: 3*b*b + 4*b*d + 4*p*c*c + 4*p*c*d + 32*d*d
# O19 Gross lattice: from right order basis (1/2,0,1/2,0),(0,1/4,0,5/4),(0,0,1,0),(0,0,0,2) in (-1,-23)
O19 = [(F(1,2),F(0),F(1,2),F(0)), (F(0),F(1,4),F(0),F(5,4)), (F(0),F(0),F(1),F(0)), (F(0),F(0),F(0),F(2))]
def nrd(x): return x[0]**2 + x[1]**2 + p*x[2]**2 + p*x[3]**2
# Gross lattice = span of (2x - tr x) over basis: imaginary parts doubled
G = [(2*b[1], 2*b[2], 2*b[3]) for b in O19]
print("Gross generators (i,j,k coords):", G)
# Z-span of these 4 vectors in Q^3; find a basis by brute force HNF
from math import gcd
den = 2
M = [[int(x*den) for x in g] for g in G]
def hnf_rows(M):
    M = [r[:] for r in M if any(r)]; out = []
    for j in range(3):
        while True:
            nz = [i for i, r in enumerate(M) if r[j] != 0]
            if len(nz) <= 1: break
            i0 = min(nz, key=lambda i: abs(M[i][j]))
            for i in nz:
                if i != i0:
                    q = M[i][j] // M[i0][j]; M[i] = [a - q*b for a, b in zip(M[i], M[i0])]
        nz = [i for i, r in enumerate(M) if r[j] != 0]
        if not nz: continue
        piv = M.pop(nz[0])
        if piv[j] < 0: piv = [-a for a in piv]
        out.append(piv); M = [r for r in M if any(r)]
    return out
Bz = hnf_rows(M)
Bq = [tuple(F(a, den) for a in r) for r in Bz]
print("Gross(O19) basis:", Bq)
def qform(v): return v[0]**2 + p*v[1]**2 + p*v[2]**2
# Gram in this basis
def bil(x, y): return (qform(tuple(a+b for a, b in zip(x, y))) - qform(x) - qform(y))/2
Gram = [[bil(x, y) for y in Bq] for x in Bq]
print("Gram O19 Gross:", Gram)
N = 60
def counts(Q, R):
    r = [0]*(N+1)
    for co in itertools.product(range(-R, R+1), repeat=3):
        q = Q(*co)
        if 0 < q <= N: r[q] += 1
    return r
Q19 = lambda a, b, c: qform(tuple(a*Bq[0][t] + b*Bq[1][t] + c*Bq[2][t] for t in range(3)))
r1728 = counts(Q1728, 12); r0 = counts(Q0, 12); r19 = counts(lambda a,b,c: int(Q19(a,b,c)), 12)
# sanity: larger box same
assert r1728 == counts(Q1728, 16) and r0 == counts(Q0, 16) and r19 == counts(lambda a,b,c: int(Q19(a,b,c)), 16)
print("r0   ", r0[1:])
print("r1728", r1728[1:])
print("r19  ", r19[1:])
# Hurwitz class numbers
def hurwitz(D):
    if D % 4 not in (0, 3): return F(0)
    h = F(0)
    for a in range(1, int(math.isqrt(D//3)) + 2):
        for b in range(-a+1, a+1):
            if (b*b + D) % (4*a): continue
            c = (b*b + D)//(4*a)
            if c < a: continue
            if b < 0 and (a == c): continue
            g = math.gcd(math.gcd(a, abs(b)), c)
            w = F(1)
            if a == b == c: w = F(1,3)
            elif a == c and b == 0: w = F(1,2)
            h += w
    return h
units = {"0": 6, "1728": 4, "19": 2}
for D in range(1, N+1):
    photon = F(r0[D], 6) + F(r1728[D], 4) + F(r19[D], 2)
    H = hurwitz(D)
    leg = 0 if D % p == 0 else (1 if pow((-D) % p, (p-1)//2, p) == 1 else -1)
    alpha = r0[D] - 2*r1728[D] + r19[D]; beta = r0[D] - r1728[D]
    if photon or H:
        print(D, "photon", photon, "H", H, "(-D/p)", leg, "ratio", (photon / H) if H else None, "golden c(D) =", alpha, "+", beta, "λ")
