# Rank-24 and rank-32 ladder checks: Siegel mass, Niemeier automorphism orders, mass weights,
# Siegel-Weil root average, Leech 2-neighbour row, degree-1 gaps, and Bernoulli primes.
from sage.all import *

def siegel_mass(n):
    # even unimodular, rank n = 0 mod 8: |B_{n/2}|/n * prod_{j=1}^{n/2-1} |B_{2j}|/(4j)
    k = n // 2
    m = abs(bernoulli(k)) / n
    for j in range(1, k):
        m *= abs(bernoulli(2 * j)) / (4 * j)
    return m

for n in (8, 16, 24, 32):
    m = siegel_mass(n)
    print("mass(%d) =" % n, m, "  numerator factored:", factor(m.numerator()))

def WA(n): return factorial(n + 1)
def WD(n): return 2 ** (n - 1) * factorial(n)
WE = {6: 51840, 7: 2903040, 8: 696729600}

# (name, Weyl group order, |G| = |G1||G2| from Conway-Sloane Table 16.1, Coxeter number h)
niemeier = [
    ("D24",       WD(24),                         1,           46),
    ("D16E8",     WD(16) * WE[8],                 1,           30),
    ("E8^3",      WE[8] ** 3,                     6,           30),
    ("A24",       WA(24),                         2,           25),
    ("D12^2",     WD(12) ** 2,                    2,           22),
    ("A17E7",     WA(17) * WE[7],                 2,           18),
    ("D10E7^2",   WD(10) * WE[7] ** 2,            2,           18),
    ("A15D9",     WA(15) * WD(9),                 2,           16),
    ("D8^3",      WD(8) ** 3,                     6,           14),
    ("A12^2",     WA(12) ** 2,                    4,           13),
    ("A11D7E6",   WA(11) * WD(7) * WE[6],         2,           12),
    ("E6^4",      WE[6] ** 4,                     48,          12),
    ("A9^2D6",    WA(9) ** 2 * WD(6),             4,           10),
    ("D6^4",      WD(6) ** 4,                     24,          10),
    ("A8^3",      WA(8) ** 3,                     12,          9),
    ("A7^2D5^2",  WA(7) ** 2 * WD(5) ** 2,        8,           8),
    ("A6^4",      WA(6) ** 4,                     24,          7),
    ("A5^4D4",    WA(5) ** 4 * WD(4),             48,          6),
    ("D4^6",      WD(4) ** 6,                     2160,        6),
    ("A4^6",      WA(4) ** 6,                     240,         5),
    ("A3^8",      WA(3) ** 8,                     2688,        4),
    ("A2^12",     WA(2) ** 12,                    2 * 95040,   3),
    ("A1^24",     WA(1) ** 24,                    244823040,   2),
]
Co0 = 8315553613086720000
assert Co0 == 2**22 * 3**9 * 5**4 * 7**2 * 11 * 13 * 23
aut = {name: W * G for (name, W, G, h) in niemeier}
aut["Leech"] = Co0
cox = {name: h for (name, W, G, h) in niemeier}
cox["Leech"] = 0

M24 = siegel_mass(24)
S = sum(QQ(1) / a for a in aut.values())
print("\nSum 1/|Aut| over 24 Niemeier =", S)
print("equals Siegel mass(24)?", S == M24)

# Siegel-Weil at q^1: mass-weighted average root count = 65520/691, average Coxeter number = -1/B_12
avg_roots = sum(QQ(24 * cox[L]) / aut[L] for L in aut) / M24
print("mass-weighted <#roots> =", avg_roots, " (65520/691 =", QQ(65520) / 691, ")")
print("mass-weighted <h> =", avg_roots / 24, " -1/B_12 =", -1 / bernoulli(12))

pi = {L: (QQ(1) / aut[L]) / M24 for L in aut}
print("\npi(Leech) =", pi["Leech"], "~", RR(pi["Leech"]))
print("pi(A1^24) =", pi["A1^24"], "~", RR(pi["A1^24"]))
top = sorted(pi.items(), key=lambda t: -t[1])[:5]
print("largest weights:", [(L, RR(v)) for L, v in top])
mixed = 1 - sum(v ** 2 for v in pi.values())
print("1 - sum pi^2 =", RR(mixed), "; half =", RR(mixed / 2))
print("  exact denominator of (1-sum pi^2)/2 factored:", factor((mixed / 2).denominator()))
print("pi(Leech)*pi(A1^24) =", RR(pi["Leech"] * pi["A1^24"]))

# Leech 2-neighbour row: type-2 classes -> Leech, type-4 classes -> N(A1^24)
N24 = lambda p: sum(p ** i for i in range(23)) + p ** 11
t2 = 196560 // 2
t4 = 398034000 // 48
print("\nLeech row: 98280 + 8292375 =", t2 + t4, " N24(2) =", N24(2))
print("reciprocity: b(A1^24 -> Leech) = 8292375*|Aut A1^24|/|Co0| =", QQ(t4) * aut["A1^24"] / Co0)

# degree-1 eigenvector v_L = |R(L)| - 65520/691 and the Leech row at p=2
tau = lambda n: delta_qexp(n + 1)[n]
lam24 = lambda p: tau(p) ** 2 - p ** 11 + sum(p ** i for i in range(1, 22))
c = QQ(65520) / 691
vL, vA = -c, 48 - c
print("lam24(2) =", lam24(2), "; Leech row check: 98280 vL + 8292375 vA == lam24(2) vL ?",
      t2 * vL + t4 * vA == lam24(2) * vL)

# gaps and Leech shell counts
leech = (eisenstein_series_qexp(12, 40, normalization='constant') - c * delta_qexp(40))
leech = [ZZ(x) for x in leech.list()]
for p in (2, 3, 5):
    g24 = N24(p) - lam24(p)
    s11 = sigma(p ** 2, 11)
    print("p=%d gap24 = %d = (1+p^11-tau)(1+p^11+tau)? %s ; = sigma11(p^2)-tau(p^2)? %s ; = 691/65520*|Leech norm 2p^2|? %s ; 691|gap? %s"
          % (p, g24, g24 == (1 + p**11 - tau(p)) * (1 + p**11 + tau(p)), g24 == s11 - tau(p**2),
             g24 == QQ(691) / 65520 * leech[p**2], g24 % 691 == 0))
    N16 = sum(p ** i for i in range(15)) + p ** 7
    lam16 = (1 + p + p**2 + p**3) * tau(p) + sum(p ** i for i in range(4, 11)) + p ** 7
    g16 = N16 - lam16
    print("      gap16 = %d = (1+p+p^2+p^3)*691/65520*|Leech norm 2p|? %s" %
          (g16, g16 == (1 + p + p**2 + p**3) * QQ(691) / 65520 * leech[p]))
    lamBFW = tau(p) * sum(p ** i for i in range(12))
    print("      Ikeda/BFW mode Delta_11[12]: lambda = %d ; gap = [12]_p (1+p^11-tau)? %s"
          % (lamBFW, N24(p) - lamBFW == sum(p ** i for i in range(12)) * (1 + p**11 - tau(p))))
print("N24(p) = [12]_p (1+p^11)?", all(N24(p) == sum(p**i for i in range(12)) * (1 + p**11) for p in primes(50)))

# rank 32: degree-1 mode with f16 = E4*Delta
f16 = (eisenstein_series_qexp(4, 40, normalization='constant') * delta_qexp(40)).list()
a16 = lambda n: ZZ(f16[n])
N32 = lambda p: sum(p ** i for i in range(31)) + p ** 15
lam32 = lambda p: a16(p) ** 2 - p ** 15 + sum(p ** i for i in range(1, 30))
c32 = QQ(16320) / 3617
E16 = eisenstein_series_qexp(16, 40, normalization='constant').list()
ext32 = [E16[i] - c32 * f16[i] for i in range(40)]
print("\nrank-32 extremal theta first coeffs:", ext32[:5])
for p in (2, 3, 5):
    g32 = N32(p) - lam32(p)
    print("p=%d gap32 = %d ; = (1+p^15-a)(1+p^15+a)? %s ; = 3617/16320*|ext32 norm 2p^2|? %s ; 3617|gap? %s"
          % (p, g32, g32 == (1 + p**15 - a16(p)) * (1 + p**15 + a16(p)),
             g32 == QQ(3617) / 16320 * ext32[p**2], g32 % 3617 == 0))
print("gap32(2) factored:", factor(N32(2) - lam32(2)), "; gap24(2):", factor(N24(2) - lam24(2)),
      "; gap16(2):", factor(31095))

# 240 bridge: E4*E12 - E16 = c*E4*Delta
E4 = eisenstein_series_qexp(4, 10, normalization='constant')
E12 = eisenstein_series_qexp(12, 10, normalization='constant')
E16s = eisenstein_series_qexp(16, 10, normalization='constant')
d = E4 * E12 - E16s
cc = d[1]
print("\nE4E12 - E16 = c E4Delta with c =", cc, "=", factor(cc), "; check:",
      all(d[i] == cc * f16[i] for i in range(10)))
print("BW32 = Leech*E8 - 240 f16:", all(ext32[i] == (leech[:10] and sum(leech[j] * E4[i - j] for j in range(i + 1))) - 240 * f16[i] for i in range(10)))

# Bernoulli numerators (the irregular-prime ladder)
for k in (12, 16, 20, 24):
    print("num(B_%d/%d) =" % (k, 2 * k), factor((bernoulli(k) / (2 * k)).numerator()))
