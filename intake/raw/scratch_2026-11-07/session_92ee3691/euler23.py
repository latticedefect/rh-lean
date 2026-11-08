from fractions import Fraction as F
import itertools, math
N = 120
# norm forms in integer coordinates (a, b, c, d)
def n1728(a, b, c, d):   # Lam1 5: x = a + b i + c (1+j)/2 + d (i+k)/2 in (-1,-23)
    q0, q1, q2, q3 = a + F(c, 2), b + F(d, 2), F(c, 2), F(d, 2)
    return q0*q0 + q1*q1 + 23*q2*q2 + 23*q3*q3
def n0(a, b, c, d):      # Lam0 7: x = a + b (1+i)/2 + c (j+k)/2 + d (i+k)/3 in (-3,-23)
    q0, q1, q2, q3 = a + F(b, 2), F(b, 2) + F(d, 3), F(c, 2), F(c, 2) + F(d, 3)
    return q0*q0 + 3*q1*q1 + 23*q2*q2 + 69*q3*q3
def n19(a, b, c, d):     # O19: a + b (1+j)/2 + c (i+5k)/4 + d 2k in (-1,-23)
    q0, q1, q2, q3 = a + F(b, 2), F(c, 4), F(b, 2), F(5*c, 4) + 2*d
    return q0*q0 + q1*q1 + 23*q2*q2 + 23*q3*q3
def gram(f):
    E = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    G = [[None]*4 for _ in range(4)]
    for s in range(4):
        for t in range(4):
            es = E[s]; et = E[t]
            v = tuple(x+y for x, y in zip(es, et))
            G[s][t] = (f(*v) - f(*es) - f(*et))/2 if s != t else f(*es)
    return G
for name, f in (("1728", n1728), ("0", n0), ("19", n19)):
    print(name, "Gram:", [[str(x) for x in r] for r in gram(f)])
def theta(f, R):
    r = [0]*(N+1)
    for v in itertools.product(range(-R, R+1), repeat=4):
        q = f(*v)
        assert q.denominator == 1
        if q <= N: r[int(q)] += 1
    return r
import sys
R = 12
th = {}
for name, f in (("1728", n1728), ("0", n0), ("19", n19)):
    th[name] = theta(f, R)
    print(name, th[name][:25])
units = {"1728": 4, "0": 6, "19": 2}
def sigma(n): return sum(d for d in range(1, n+1) if n % d == 0 and d % 23 != 0)
t = []
for n in range(1, 30):
    tr = sum(F(th[k][n], units[k]) for k in th)
    t.append((n, tr, sigma(n), tr - sigma(n)))
print("n, trace, sigma*, trace - sigma:", t)

# Q(lam), lam^2 = 1 - lam ; elements (x, y) = x + y lam
class K:
    def __init__(s, x, y=0): s.x, s.y = F(x), F(y)
    def __add__(s, o): o = o if isinstance(o, K) else K(o); return K(s.x+o.x, s.y+o.y)
    __radd__ = __add__
    def __neg__(s): return K(-s.x, -s.y)
    def __sub__(s, o): return s + (-(o if isinstance(o, K) else K(o)))
    def __rsub__(s, o): return K(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, K) else K(o)
        # (x + y l)(u + v l) = xu + (xv + yu) l + yv l^2 = xu + yv + (xv + yu - yv) l
        return K(s.x*o.x + s.y*o.y, s.x*o.y + s.y*o.x - s.y*o.y)
    __rmul__ = __mul__
    def conj(s): return K(s.x - s.y, -s.y)   # lam -> -1 - lam
    def norm(s): return (s * s.conj()).x
    def inv(s):
        n = s.norm(); c = s.conj(); return K(c.x/n, c.y/n)
    def __truediv__(s, o): o = o if isinstance(o, K) else K(o); return s * o.inv()
    def __eq__(s, o): o = o if isinstance(o, K) else K(o); return s.x == o.x and s.y == o.y
    def __repr__(s): return f"{s.x}+{s.y}l" if s.y else f"{s.x}"
names = ["0", "1728", "19"]
u = [units[k] for k in names]
r = [th[k] for k in names]
# solve sum_i c_i r_i(n)/u_i = target(n) for n = 0, 1, 2 : (0, 1, lam)
A = [[K(F(r[i][n], u[i])) for i in range(3)] for n in range(3)]
b = [K(0), K(1), K(0, 1)]
# Gaussian elimination over K
M = [A[n][:] + [b[n]] for n in range(3)]
for col in range(3):
    piv = next(rw for rw in range(col, 3) if not (M[rw][col] == 0))
    M[col], M[piv] = M[piv], M[col]
    pv = M[col][col]
    M[col] = [x / pv for x in M[col]]
    for rw in range(3):
        if rw != col and not (M[rw][col] == 0):
            fct = M[rw][col]
            M[rw] = [x - fct * y for x, y in zip(M[rw], M[col])]
c = [M[i][3] for i in range(3)]
print("coefficients c_i (on theta_i/|O_i^x|), order 0, 1728, 19:", c)
a = [sum((c[i] * K(F(r[i][n], u[i])) for i in range(3)), K(0)) for n in range(N+1)]
print("a_n, n=0..30:", a[:31])
ok_mult = True; bad = []
for m in range(1, N+1):
    for n in range(1, N//m + 1):
        if math.gcd(m, n) == 1 and m*n <= N:
            if not (a[m*n] == a[m]*a[n]): ok_mult = False; bad.append((m, n))
print("multiplicative for coprime m n with mn <=", N, ":", ok_mult, bad[:5])
primes = [q for q in range(2, N+1) if all(q % d for d in range(2, int(q**0.5)+1))]
ok_hecke = True
for q in primes:
    e = 2
    while q**e <= N:
        lhs = a[q**e]; rhs = a[q]*a[q**(e-1)] - (q if q != 23 else 0) * a[q**(e-2)]
        if not (lhs == rhs): ok_hecke = False; print("hecke fails", q, e, lhs, rhs)
        e += 1
print("prime-power recursion a_{q^e} = a_q a_{q^{e-1}} - q a_{q^{e-2}} (q != 23), a_{23^e} = a_23^e:", ok_hecke)
ok_trace = all(a[n] + a[n].conj() == K(t[n-1][3]) for n in range(1, 30))
print("a_n + a_n' = trace formula t(n) for n < 30:", ok_trace)
import math as mm
s5 = mm.sqrt(5)
worst = 0
for q in primes:
    if q == 23: continue
    for sgn in (1, -1):
        lamv = (-1 + sgn*s5)/2
        val = float(a[q].x) + float(a[q].y)*lamv
        worst = max(worst, abs(val)/(2*mm.sqrt(q)))
print("max |a_p|/(2 sqrt p) over p <=", N, "both embeddings:", worst)
print("a_p for primes:", [(q, a[q]) for q in primes[:15]])
