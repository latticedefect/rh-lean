# Anisotropy ladder above rank 16.
# (1) degree-4 coordinate defects of E8^k (k=2,3,4), D16+, and the Construction-A lattice of RM(2,5) (rank 32):
#     defect(n) = sum_{|v|^2=2n} v_1^4 - |S_n| (2n)^2 E_{S^{N-1}}[x_1^4]; predicted D(2)/D(1) = a_2 of the
#     weight N/2+4 cusp form: -24 (Delta), 216 (E4 Delta), 456 (E4^2 Delta).
# (2) the Leech lattice, degree 12: D(n) along e_1 for n = 2, 3, 4 via a Golay-code refined theta series;
#     predicted D(n) = D(2) [q^n] Delta^2 (Delta^2 = q^2 - 48 q^3 + 1080 q^4 - ...).
from sage.all import *
from itertools import product

def sphere_moment(N, d):
    # E[x_1^d] on the unit sphere of R^N, d even
    num = prod(range(1, d, 2))
    den = prod(N + 2 * j for j in range(d // 2))
    return QQ(num) / den

# --- E8 shells (doubled coordinates y = 2x), moments of x_1^4 per shell
def e8_shells(nmax):
    shells = {n: [] for n in range(nmax + 1)}
    R = range(-2 * 3, 2 * 3 + 1)
    for par in (0, 1):
        vals = [a for a in R if a % 2 == par]
        def rec(prefix, s):
            if len(prefix) == 8:
                if sum(prefix) % 4 == 0 and s % 8 == 0 and s // 8 <= nmax:
                    shells[s // 8].append(tuple(prefix))
                return
            for a in vals:
                if s + a * a <= 8 * nmax:
                    rec(prefix + [a], s + a * a)
        rec([], 0)
    return shells

sh = e8_shells(3)
r8 = {n: len(sh[n]) for n in sh}
m4 = {n: sum(QQ(y[0]) ** 4 / 16 for y in sh[n]) for n in sh}
print("E8 shell sizes", r8, " sum x1^4:", m4)

def e8k_defect(k, n):
    # E8^k, direction e_1 in the first factor
    E4 = eisenstein_series_qexp(4, n + 2, normalization='constant')
    rest = (E4 ** (k - 1)).list()
    full = (E4 ** k).list()
    mom = sum(m4[m] * rest[n - m] for m in range(1, n + 1))
    return mom - full[n] * (2 * n) ** 2 * sphere_moment(8 * k, 4)

for k in (2, 3, 4):
    d1, d2, d3 = e8k_defect(k, 1), e8k_defect(k, 2), e8k_defect(k, 3)
    print("E8^%d degree-4 defects: D1=%s D2=%s D3=%s ; D2/D1=%s D3/D1=%s" % (k, d1, d2, d3, d2 / d1, d3 / d1))
D = delta_qexp(6)
f16 = (eisenstein_series_qexp(4, 6, normalization='constant') * D).list()
f20 = (eisenstein_series_qexp(4, 6, normalization='constant') ** 2 * D).list()
print("cusp forms a_2, a_3:  Delta", D[2], D[3], "  E4Delta", f16[2], f16[3], "  E4^2Delta", f20[2], f20[3])

# --- D16+ shells 1, 2 (coordinates doubled: z = 2x)
def d16plus_shell(n):
    out = []
    # integer part: x in Z^16, sum even, |x|^2 = 2n ; half part: x in (Z+1/2)^16, sum even
    target = 8 * n  # |z|^2 = 4|x|^2 = 8n
    for par in (0, 1):
        vals = [a for a in range(-6, 7) if a % 2 == par] if par == 1 else [a for a in range(-6, 7, 2)]
        def rec(prefix, s):
            if len(prefix) == 16:
                if s == target and (sum(prefix) // 2) % 2 == 0:
                    out.append(tuple(prefix))
                return
            rem = 16 - len(prefix)
            minrest = (rem - 1) * (1 if par == 1 else 0)
            for a in vals:
                if s + a * a + minrest <= target:
                    rec(prefix + [a], s + a * a)
        rec([], 0)
    return out
for n in (1, 2):
    S = d16plus_shell(n)
    mom = sum(QQ(z[0]) ** 4 / 16 for z in S)
    print("D16+ shell %d: |S|=%d defect=%s" % (n, len(S), mom - len(S) * (2 * n) ** 2 * sphere_moment(16, 4)))

# --- Construction A of RM(2,5): rank 32, v = x/sqrt2, x mod 2 in RM(2,5)
C = codes.ReedMullerCode(GF(2), 2, 5)
W = [c for c in C]
wt8_with_1 = sum(1 for c in W if c.hamming_weight() == 8 and c[0] == 1)
wt8 = sum(1 for c in W if c.hamming_weight() == 8)
# shell 1 (|v|^2 = 2, |x|^2 = 4): (+-2) e_i : 64 vectors ; shell 2 (|x|^2 = 8): (+-2,+-2) pairs and (+-1)^8 on weight-8 words
S1, M1 = 64, QQ(2 * 16) / 4
S2 = 4 * binomial(32, 2) + wt8 * 2 ** 8
M2 = QQ(4 * 31 * 16 + wt8_with_1 * 2 ** 8 * 1) / 4
d1 = M1 - S1 * 4 * sphere_moment(32, 4)
d2 = M2 - S2 * 16 * sphere_moment(32, 4)
print("RM(2,5) Construction A: weight-8 words", wt8, "(through coord 1:", wt8_with_1, ") |S1|,|S2| =", S1, S2,
      " D1=%s D2=%s D2/D1=%s" % (d1, d2, d2 / d1))

# --- Leech lattice refined theta (sqrt8 * Leech = {x even, x/2 mod 2 in Golay, sum x = 0 mod 8}
#     union the same + (-3, 1^23)); weight x_1^k on coordinate 1, t = q^(1/16)
G = codes.GolayCode(GF(2), extended=True)
A = {}
for c in G:
    w = c.hamming_weight()
    e = int(c[0])
    A[(w, e)] = A.get((w, e), 0) + 1
print("Golay (weight, has coord 1) counts:", sorted(A.items()))
K = QuadraticField(-1, 'I'); I = K.gen()
NMAX = 4                 # shells |v|^2/2 <= 4
TMAX = 16 * NMAX         # t-exponent = sum x_i^2 / 2 ... (|v|^2/2 = sum x^2/16 -> t^(sum x^2))
P = PowerSeriesRing(K, 't', default_prec=TMAX + 1); t = P.gen()

def factor_series(s, b, j, k):
    # sum over x = s + 2y, y = b mod 2, of I^(j y) * x^k * t^(x^2)
    tot = P(0)
    for y in range(-6, 7):
        if y % 2 != b: continue
        x = s + 2 * y
        if x * x > TMAX: continue
        tot += I ** (j * y) * (x ** k) * t ** (x * x)
    return tot

def refined(k):
    tot = P(0)
    for (s1, s) in ((0, 0), (-3, 1)):     # even half, odd half (shift (-3,1^23))
        for j in range(4):
            f = {b: factor_series(s, b, j, 0) for b in (0, 1)}
            f1 = {b: factor_series(s1, b, j, k) for b in (0, 1)}
            for (w, e), cnt in A.items():
                ones_rest = w - e
                tot += cnt * f1[e] * f[1] ** ones_rest * f[0] ** (23 - ones_rest)
    return tot / 4

th0 = refined(0)
counts = [th0[16 * n] for n in range(NMAX + 1)]
print("Leech shell counts from refined theta:", counts, "(expect 1, 0, 196560, 16773120, 398034000)")
th12 = refined(12)
Dsq = (delta_qexp(NMAX + 1) ** 2).list()
defs = {}
for n in range(2, NMAX + 1):
    mom = QQ(th12[16 * n]) / 8 ** 6           # v_1 = x_1 / sqrt8
    defs[n] = mom - QQ(counts[n]) * (2 * n) ** 6 * sphere_moment(24, 12)
    print("Leech degree-12 defect D(%d) = %s" % (n, defs[n]))
print("D(3)/D(2) =", defs[3] / defs[2], " D(4)/D(2) =", defs[4] / defs[2], "  Delta^2 coeffs:", Dsq[2:NMAX + 1])
# sanity: lower even degrees vanish (11-design)
for k in (2, 4, 6, 8, 10):
    thk = refined(k)
    print("deg %d defect at n=2,3:" % k, [QQ(thk[16 * n]) / 8 ** (k // 2) - QQ(counts[n]) * (2 * n) ** (k // 2) * sphere_moment(24, k) for n in (2, 3)])
