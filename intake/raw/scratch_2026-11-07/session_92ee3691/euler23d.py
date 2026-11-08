from fractions import Fraction as F
import pickle, math
th = pickle.load(open('/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/th23.pkl', 'rb'))
N = 100
class K:
    def __init__(s, x, y=0): s.x, s.y = F(x), F(y)
    def __add__(s, o): o = o if isinstance(o, K) else K(o); return K(s.x+o.x, s.y+o.y)
    __radd__ = __add__
    def __neg__(s): return K(-s.x, -s.y)
    def __sub__(s, o): return s + (-(o if isinstance(o, K) else K(o)))
    def __mul__(s, o):
        o = o if isinstance(o, K) else K(o)
        return K(s.x*o.x + s.y*o.y, s.x*o.y + s.y*o.x - s.y*o.y)
    __rmul__ = __mul__
    def conj(s): return K(s.x - s.y, -s.y)
    def norm(s): return (s * s.conj()).x
    def inv(s): n = s.norm(); c = s.conj(); return K(c.x/n, c.y/n)
    def __truediv__(s, o): o = o if isinstance(o, K) else K(o); return s * o.inv()
    def __eq__(s, o): o = o if isinstance(o, K) else K(o); return s.x == o.x and s.y == o.y
    def __repr__(s): return f"{s.x}+{s.y}l"
names = ["0", "1728", "19"]; units = {"0": 6, "1728": 4, "19": 2}
r = [th[k] for k in names]; u = [units[k] for k in names]
A = [[K(F(r[i][n], u[i])) for i in range(3)] for n in range(3)]
b = [K(0), K(1), K(0, 1)]
M = [A[n][:] + [b[n]] for n in range(3)]
for col in range(3):
    piv = next(rw for rw in range(col, 3) if not (M[rw][col] == 0))
    M[col], M[piv] = M[piv], M[col]
    pv = M[col][col]; M[col] = [x / pv for x in M[col]]
    for rw in range(3):
        if rw != col and not (M[rw][col] == 0):
            fct = M[rw][col]; M[rw] = [x - fct * y for x, y in zip(M[rw], M[col])]
c = [M[i][3] for i in range(3)]
print("c (on theta_i/|O_i^x|; order 0, 1728, 19):", c)
a = [sum((c[i] * K(F(r[i][n], u[i])) for i in range(3)), K(0)) for n in range(N+1)]
integral = all(x.x.denominator == 1 and x.y.denominator == 1 for x in a)
print("all a_n in Z[lam]:", integral)
print("a_n n<=30:", a[:31])
ok = all(a[m*n] == a[m]*a[n] for m in range(1, N+1) for n in range(1, N//m+1) if math.gcd(m, n) == 1)
print("multiplicative (coprime, mn <= 100):", ok)
primes = [q for q in range(2, N+1) if all(q % d for d in range(2, int(q**0.5)+1))]
okh = True
for q in primes:
    e = 2
    while q**e <= N:
        rhs = a[q]*a[q**(e-1)] - (0 if q == 23 else q)*a[q**(e-2)]
        if not (a[q**e] == rhs): okh = False; print("fail", q, e)
        e += 1
print("prime powers:", okh)
def sigma(n): return sum(d for d in range(1, n+1) if n % d == 0 and d % 23)
trace_ok = all(a[n] + a[n].conj() == sum(F(r[i][n], u[i]) for i in range(3)) - sigma(n) for n in range(1, N+1))
print("trace formula a_n + a_n' = sum r_i(n)/|O_i^x| - sigma*(n), n <= 100:", trace_ok)
s5 = math.sqrt(5); worst = 0
for q in primes:
    if q == 23: continue
    for sg in (1, -1):
        val = float(a[q].x) + float(a[q].y)*(-1 + sg*s5)/2
        worst = max(worst, abs(val)/(2*math.sqrt(q)))
print("max |a_p|/(2 sqrt p), p <= 100, both embeddings:", worst)
print("a_23 =", a[23])
print("a_p:", [(q, a[q]) for q in primes])
