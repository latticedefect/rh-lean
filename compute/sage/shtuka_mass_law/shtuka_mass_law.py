# shtuka_mass_law: numerical checks of RH.ShtukaMassLaw (Vendor/Whole/Dec14/ShtukaMassLaw/ShtukaMassLaw.lean).
# Run: sage -python compute/sage/shtuka_mass_law/shtuka_mass_law.py
import time
from functools import reduce
from fractions import Fraction
from math import gcd, lcm, factorial, prod
from sage.all import Matrix, ZZ, QQ, PolynomialRing, factor, bernoulli, delta_qexp, primes, set_random_seed
import random

t0 = time.time()
random.seed(20261214)
set_random_seed(20261214)
R = PolynomialRing(QQ, 'x')
x = R.gen()

def cusp(B, N):
    n = B.nrows()
    return N * Matrix.identity(ZZ, n) - B

def law_check(B, N, m):
    """Returns (ok, g, c, rank) for the mass law on one gluing."""
    n = B.nrows()
    L = cusp(B, N)
    A = L.adjugate()
    g = A.trace()
    S = sum(m)
    # adj L = c 1 m^T with c integer
    j0 = next(j for j in range(n) if m[j] != 0)
    cq = Fraction(int(A[0, j0]), int(m[j0]))
    struct = all(Fraction(int(A[i, j])) == cq * m[j] for i in range(n) for j in range(n))
    cint = cq.denominator == 1
    dvd = (g == 0) if S == 0 else (g % S == 0)
    # charpoly linear coefficient
    chi = L.charpoly()
    lin = chi[1]
    cpol = ((-1) ** (n - 1)) * lin == g
    # product of nonzero eigenvalues when the zero eigenvalue is simple: chi / x evaluated at 0, signed
    q = R(chi) // x
    prodok = ((-1) ** (n - 1)) * q(0) == g
    return struct and cint and dvd and cpol and prodok, int(g), cq, L.rank(), dvd

print("== 1. The general law on random reciprocal integer gluings ==")
summary = {}
for kind in ["positive", "signed", "disconnected"]:
    for n in range(2, 9):
        trials = 150
        fails = 0
        zero_g = 0
        lowrank = 0
        for _ in range(trials):
            while True:
                if kind == "signed":
                    m = [random.choice([-1, 1]) * random.randint(1, 30) for _ in range(n)]
                else:
                    m = [random.randint(1, 30) for _ in range(n)]
                if reduce(gcd, m) == 1:
                    break
            T = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    v = random.randint(0, 5)
                    if kind == "disconnected" and n >= 4 and (i < n // 2) != (j < n // 2):
                        v = 0
                    T[i][j] = T[j][i] = v
            off = [[m[j] * T[i][j] if i != j else 0 for j in range(n)] for i in range(n)]
            N = max(sum(r) for r in off) + random.randint(0, 10)
            Bl = [[off[i][j] if i != j else N - sum(off[i]) for j in range(n)] for i in range(n)]
            B = Matrix(ZZ, Bl)
            assert all(m[i] * B[i, j] == m[j] * B[j, i] for i in range(n) for j in range(n))
            assert all(sum(B[i, j] for j in range(n)) == N for i in range(n))
            ok, g, c, rk, dvd = law_check(B, N, m)
            if not ok:
                fails += 1
            if g == 0:
                zero_g += 1
            if rk < n - 1:
                lowrank += 1
        summary[(kind, n)] = (trials, fails, zero_g, lowrank)
        print("  %-12s n = %d: %3d gluings, failures %d, g = 0 in %3d, rank L < n - 1 in %3d"
              % (kind, n, trials, fails, zero_g, lowrank))
total = sum(v[0] for v in summary.values())
total_fail = sum(v[1] for v in summary.values())
print("  total gluings %d, total failures %d" % (total, total_fail))

print()
print("== 2. Rank 16: 691 in every gap ==")
autE = 2 * 696729600 ** 2
autD = 2 ** 15 * factorial(16)
gg = gcd(autE, autD)
print("  autE = %d = %s, autD = %d = %s" % (autE, factor(autE), autD, factor(autD)))
print("  gcd = %s, autE/gcd = %d, autD/gcd = %d, sum = %d" % (factor(gg), autE // gg, autD // gg, (autE + autD) // gg))
mass16 = Fraction(1, autE) + Fraction(1, autD)
print("  mass = %s" % mass16)
b, c = 18225, 12870
print("  p = 2: b = %d, c = %d, b*autD == c*autE: %s, b + c = %d = %s" % (b, c, b * autD == c * autE, b + c, factor(b + c)))
dq = delta_qexp(60)
bad = []
for p in primes(2, 60):
    tau = int(dq[p])
    gap = (1 + p + p ** 2 + p ** 3) * (1 + p ** 11 - tau)
    r = (1 + p ** 11 - tau) % 691
    if gap % 691 != 0 or r != 0:
        bad.append(p)
print("  primes p < 60 with 691 not dividing (1+p+p^2+p^3)(1+p^11-tau(p)) or 1+p^11-tau(p): %s" % bad)
print("  691 | 1 + x^2 for some x mod 691: %s" % any((1 + y * y) % 691 == 0 for y in range(691)))

print()
print("== 3. Rank 24 at p = 2: Nebe-Venkov's eigenvalues (Dummigan-Fretwell table) ==")
lam = [8390655, 4192830, 2098332, 1049832, 533160, 519120, 268560, 244800, 145152, 126000, 99792, 91152, 89640,
       69552, 51552, 45792, 35640, 21600, 17280, 5040, -7920, -16128, -48528, -98280]
N24 = sum(2 ** j for j in range(23)) + 2 ** 11
print("  photonCount 24 2 = %d, first eigenvalue %d" % (N24, lam[0]))
gaps = [N24 - l for l in lam[1:]]
g24 = prod(gaps)
num24 = 1027637932586061520960267
den24 = 129477933340026851560636148613120000000
print("  23 gaps, all positive: %s" % all(v > 0 for v in gaps))
print("  product of the gaps g = %d" % g24)
print("  g mod mass numerator = %d" % (g24 % num24))
def weyl(t, n):
    if t == 'A': return factorial(n + 1)
    if t == 'D': return 2 ** (n - 1) * factorial(n)
    return {'E6': 51840, 'E7': 2903040, 'E8': 696729600}[t]
A = lambda n: ('A', n); D = lambda n: ('D', n); E6 = ('E6', 0); E7 = ('E7', 0); E8 = ('E8', 0)
tab = [([D(24)], 1), ([D(16), E8], 1), ([E8, E8, E8], 6), ([A(24)], 2), ([D(12), D(12)], 2), ([A(17), E7], 2),
       ([D(10), E7, E7], 2), ([A(15), D(9)], 2), ([D(8)] * 3, 6), ([A(12)] * 2, 4), ([A(11), D(7), E6], 2),
       ([E6] * 4, 48), ([A(9), A(9), D(6)], 4), ([D(6)] * 4, 24), ([A(8)] * 3, 12), ([A(7), A(7), D(5), D(5)], 8),
       ([A(6)] * 4, 24), ([A(5)] * 4 + [D(4)], 48), ([D(4)] * 6, 2160), ([A(4)] * 6, 240), ([A(3)] * 8, 2688),
       ([A(2)] * 12, 190080), ([A(1)] * 24, 244823040), ([], 8315553613086720000)]
auts = [prod(weyl(*cc) for cc in cs) * gl for cs, gl in tab]
mass24 = sum(Fraction(1, a) for a in auts)
print("  sum 1/|Aut| = num/den: %s" % (mass24 == Fraction(num24, den24)))
M = reduce(lcm, auts)
m24 = [M // a for a in auts]
print("  lcm |Aut| == den: %s; gcd of m_i = M/|Aut_i|: %d; sum m_i == num: %s"
      % (M == den24, reduce(gcd, m24), sum(m24) == num24))
print("  c = g / sum m = %d" % (g24 // sum(m24)))
print("  c factored: %s" % factor(g24 // sum(m24)))

print()
print("== 4. The Siegel mass numerator against the numerators N_k of zeta(1-k) ==")
def B_(k): return Fraction(int(bernoulli(k).numerator()), int(bernoulli(k).denominator()))
def mass(n):
    v = abs(B_(n // 2)) / n
    for j in range(1, n // 2):
        v *= abs(B_(2 * j)) / (4 * j)
    return v
def Nk(k): return (-B_(k) / k).numerator
for n in range(8, 104, 8):
    mn = mass(n).numerator
    pr = abs(Nk(n // 2)) * prod(abs(Nk(2 * j)) for j in range(1, n // 2))
    ratio = Fraction(mn, pr)
    print("  n = %3d: numerator == |N_{n/2}| prod_{j<n/2} |N_{2j}|: %-5s ratio %s" % (n, mn == pr, ratio))
print()
print("wall time %.1f s" % (time.time() - t0))
