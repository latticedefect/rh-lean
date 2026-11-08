from fractions import Fraction as F
import itertools, math
exec(open('/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/euler23.py').read().split("import sys")[0].split("for name, f in")[0])
N = 120
def gramf(f):
    E = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    return [[f(*E[s]) if s == t else (f(*tuple(x+y for x, y in zip(E[s], E[t]))) - f(*E[s]) - f(*E[t]))/2 for t in range(4)] for s in range(4)]
def lll_gram(G, delta=F(99,100)):
    n = len(G); B = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    def ip(u, v): return sum(u[i]*G[i][j]*v[j] for i in range(n) for j in range(n))
    k = 1
    while k < n:
        Bs = []; mu = [[F(0)]*n for _ in range(n)]
        for i in range(n):
            v = B[i][:]
            for j in range(i):
                mu[i][j] = ip(B[i], Bs[j]) / ip(Bs[j], Bs[j]); v = [a - mu[i][j]*b for a, b in zip(v, Bs[j])]
            Bs.append(v)
        for j in range(k-1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [a - q*b for a, b in zip(B[k], B[j])]
                # recompute mu row
                Bs = []; mu = [[F(0)]*n for _ in range(n)]
                for i in range(n):
                    v = B[i][:]
                    for jj in range(i):
                        mu[i][jj] = ip(B[i], Bs[jj]) / ip(Bs[jj], Bs[jj]); v = [a - mu[i][jj]*b for a, b in zip(v, Bs[jj])]
                    Bs.append(v)
        if ip(Bs[k], Bs[k]) >= (delta - mu[k][k-1]**2) * ip(Bs[k-1], Bs[k-1]): k += 1
        else: B[k], B[k-1] = B[k-1], B[k]; k = max(k-1, 1)
    return B, [[ip(B[i], B[j]) for j in range(n)] for i in range(n)]
forms = {"1728": n1728, "0": n0, "19": n19}
red = {}
for k, f in forms.items():
    B, G = lll_gram(gramf(f))
    red[k] = (B, G)
    print(k, "reduced Gram:", [[str(x) for x in row] for row in G], "basis:", [[int(x) for x in row] for row in B])
def theta_gram(G, R):
    r = [0]*(N+1)
    for v in itertools.product(range(-R, R+1), repeat=4):
        q = sum(v[i]*G[i][j]*v[j] for i in range(4) for j in range(4))
        if q <= N: r[int(q)] += 1
    return r
th = {}
for k in forms:
    G = red[k][1]
    a1 = theta_gram(G, 7); a2 = theta_gram(G, 9)
    print(k, "box-stable:", a1 == a2)
    th[k] = a2
    print(k, th[k][:25])
units = {"1728": 4, "0": 6, "19": 2}
import pickle
pickle.dump(th, open('/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/th23.pkl', 'wb'))
