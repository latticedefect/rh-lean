# code_descent (2026-12-14). Tom: "build it can you go down from e8 to z2"; "this is the sthuka";
# "and it should go up from there".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_code_descent/RUN.md):
#   QUESTION: Do Sage's codes, designs and modular forms agree with every number RH.CodeDescent states?
#   (1) RM(r, m), m <= 7: dimension, minimum distance 2^(m-r), dual = RM(m-r-1, m), self-dual iff m = 2r+1, middle codes
#   doubly even at m = 3, 5, 7, index^2 = 2^n iff m = 2r+1. (2) Construction A of RM(1, m), m = 0..4: minimal y.y and
#   count (2, 4, 24, 240, 32), det = index^2/2^n (1/2, 1/4, 1/4, 1, 64), odd dot products for m <= 2. (3) enumerators
#   of RM(1, m), m = 0..7, closed form. (4) Hamming S(3,4,8) not 4-design; Golay octads S(5,8,24) not 6-design.
#   (5) pair harmonics: harmonic, f~ = f, sums 8 (Hamming, degree 4) and 6 (Golay, degree 6); random harmonics of
#   degree 1..t vanish on the design. (6) W8 -> E4, phi24 -> 16 Delta, W_Golay -> E4^3 - 672 Delta to q^11 and q^40;
#   q^1 of Golay image 48. (7) tau(p)^2 <= 4 p^11 and theta_p for p <= 11 and p < 200.
#   HYPOTHESIS: every check agrees, and the extensions continue the pattern.
#   REFUTES: a disagreement beyond the Lean range. Stop: a disagreement inside the Lean range.
# Run: sage -python compute/sage/code_descent/code_descent.py > compute/receipts/2026-12-14_code_descent/log.txt
import itertools
import math
import random
import time
from fractions import Fraction

from sage.all import (GF, IncidenceStructure, LinearCode, delta_qexp, eisenstein_series_qexp, matrix, binomial,
                      PolynomialRing, ZZ, codes)

T0 = time.time()
random.seed(20261214)
STOP = []
REFUTE = []


def check(label, ok, inside=True):
    print(("  ok    " if ok else "  FAIL  ") + label)
    if not ok:
        (STOP if inside else REFUTE).append(label)


# ---------- (1) Reed-Muller codes, built from monomials as in the Lean, against Sage's ReedMullerCode ----------
print("== (1) Reed-Muller codes RM(r, m), m <= 7 ==")


def pt(m, x):
    return [(x >> i) & 1 for i in range(m)]


def mono_rows(r, m):
    rows = []
    for d in range(r + 1):
        for S in itertools.combinations(range(m), d):
            rows.append([int(all(pt(m, x)[i] for i in S)) for x in range(2 ** m)])
    return rows


F2 = GF(2)
for m in range(0, 8):
    for r in range(0, m + 1):
        G = matrix(F2, mono_rows(r, m))
        V = G.row_space()
        dim_formula = sum(binomial(m, i) for i in range(r + 1))
        ok_dim = V.dimension() == dim_formula == G.nrows()
        sage_ok = True
        if m >= 1:
            S = codes.ReedMullerCode(F2, r, m) if r < m else None
            if S is not None:
                sage_ok = S.dimension() == dim_formula
        dual_ok = True
        if r < m:
            D = matrix(F2, mono_rows(m - r - 1, m)).row_space()
            dual_ok = V.complement() == D if V.dimension() > 0 else True
        selfdual = (2 * dim_formula == 2 ** m) and r < m and (V == V.complement())
        ok_sd = selfdual == (m == 2 * r + 1)
        idx2 = (2 ** (2 ** m - dim_formula)) ** 2
        ok_idx = (idx2 == 2 ** (2 ** m)) == (m == 2 * r + 1)
        md = None
        if dim_formula <= 22:
            C = LinearCode(G)
            md = C.minimum_distance()
            ok_md = md == 2 ** (m - r)
        else:
            ok_md = True
        de = ""
        if m == 2 * r + 1 and r >= 1:
            if dim_formula <= 22:
                wd = LinearCode(G).weight_distribution()
                de_ok = all(c == 0 for w, c in enumerate(wd) if w % 4)
            else:
                # m = 7: 200000 random words
                Gl = [list(map(int, row)) for row in G.rows()]
                de_ok = True
                for _ in range(200000):
                    w = [0] * (2 ** m)
                    for row in Gl:
                        if random.getrandbits(1):
                            w = [a ^ b for a, b in zip(w, row)]
                    if sum(w) % 4:
                        de_ok = False
                        break
            de = f" doubly-even={de_ok}"
            check(f"RM({r},{m}) middle code doubly even ({'all words' if dim_formula <= 22 else '200000 random words'})",
                  de_ok, inside=True)
        print(f"  RM({r},{m}): dim {V.dimension()} (formula {dim_formula}, sage RM {sage_ok}) "
              f"d={md if md is not None else '-'} dual=RM({m - r - 1},{m}):{dual_ok} self-dual={selfdual}{de}")
        check(f"RM({r},{m}) dimension/dual/self-dual/index", ok_dim and sage_ok and dual_ok and ok_sd and ok_idx)
        check(f"RM({r},{m}) minimum distance 2^(m-r)" + ("" if md is not None else " (not computed, dim > 22)"), ok_md)

# ---------- (2) Construction A of RM(1, m): minimal vectors, determinant, integrality ----------
print("== (2) Lambda_m = Construction A of RM(1, m), m = 0..4 ==")


def aff_words(m):
    ws = set()
    for s in range(2):
        for a in range(2 ** m):
            ws.add(tuple((s + sum(((a >> i) & 1) * pt(m, x)[i] for i in range(m))) % 2 for x in range(2 ** m)))
    return ws


def vectors_upto(n, N):
    """all y in Z^n with y.y <= N"""
    out = []

    def rec(prefix, rem):
        if len(prefix) == n:
            out.append(tuple(prefix))
            return
        b = int(math.isqrt(rem))
        for a in range(-b, b + 1):
            rec(prefix + [a], rem - a * a)
    rec([], N)
    return out


expected_units = {0: (1, 2), 1: (1, 4), 2: (2, 24), 3: (4, 240), 4: (4, 32)}
expected_det = {0: Fraction(1, 2), 1: Fraction(1, 4), 2: Fraction(1, 4), 3: Fraction(1), 4: Fraction(64)}
for m in range(0, 5):
    n = 2 ** m
    W = aff_words(m)
    vs = [y for y in vectors_upto(n, 4) if any(y) and tuple(c % 2 for c in y) in W]
    mn = min(sum(c * c for c in y) for y in vs)
    cnt = sum(1 for y in vs if sum(c * c for c in y) == mn)
    k = len(W).bit_length() - 1
    det = Fraction(2 ** (2 * (n - k)), 2 ** n)
    odd = any(sum(a * b for a, b in zip(y, z)) % 2 for y in vs[:200] for z in vs[:200])
    print(f"  m={m}: |RM(1,m)|=2^{k}, min y.y={mn}, minimal vectors {cnt}, det {det}, odd dot product present: {odd}")
    check(f"Lambda_{m} minimal norm and count {expected_units[m]}", (mn, cnt) == expected_units[m])
    check(f"Lambda_{m} det {expected_det[m]}", det == expected_det[m])
    check(f"Lambda_{m} integral iff m >= 3", odd == (m <= 2))
y2 = [y for y in vectors_upto(4, 2) if sum(c * c for c in y) == 2]
check("all 24 y in Z^4 with y.y = 2 have even sum and shape (+-1,+-1,0,0)",
      len(y2) == 24 and all(sum(y) % 2 == 0 and sorted(map(abs, y)) == [0, 0, 1, 1] for y in y2))

# ---------- (3) weight enumerators of RM(1, m) ----------
print("== (3) weight enumerators of RM(1, m), m = 0..7 ==")
R = PolynomialRing(ZZ, 'x,y')
x, y = R.gens()
for m in range(0, 8):
    W = aff_words(m)
    poly = sum(x ** (2 ** m - sum(w)) * y ** sum(w) for w in W)
    closed = (x + y) if m == 0 else x ** (2 ** m) + (2 ** (m + 1) - 2) * (x * y) ** (2 ** (m - 1)) + y ** (2 ** m)
    print(f"  m={m}: {poly}" if m <= 3 else f"  m={m}: matches closed form: {poly == closed}")
    check(f"W(RM(1,{m})) closed form", poly == closed)

# ---------- (4) designs ----------
print("== (4) designs ==")
ham = [w for w in aff_words(3) if sum(w) == 4]
ham_blocks = [[i for i in range(8) if w[i]] for w in ham]
IH = IncidenceStructure(list(range(8)), ham_blocks)
check("Hamming weight-4 words: 3-(8,4,1) design", IH.is_t_design(3, 8, 4, 1))
check("Hamming weight-4 words: not a 4-design", not IH.is_t_design(4))
golayMask = [13062145, 4845570, 13938692, 7221256, 10170384, 11952160, 15515712, 2019456, 4038912, 8077824,
             11654144, 14919680]
gwords = []
for c in range(4096):
    mm = 0
    for i in range(12):
        if (c >> i) & 1:
            mm ^= golayMask[i]
    gwords.append([(mm >> j) & 1 for j in range(24)])
wd = [0] * 25
for w in gwords:
    wd[sum(w)] += 1
sage_golay_wd = list(codes.GolayCode(F2).weight_distribution())
check(f"Lean Golay weight distribution {[(i, c) for i, c in enumerate(wd) if c]} = Sage's extended Golay",
      wd == sage_golay_wd)
octads = [[i for i in range(24) if w[i]] for w in gwords if sum(w) == 8]
IG = IncidenceStructure(list(range(24)), octads)
check("Golay octads: 5-(24,8,1) design", IG.is_t_design(5, 24, 8, 1))
check("Golay octads: not a 6-design", not IG.is_t_design(6))

# ---------- (5) harmonics ----------
print("== (5) pair harmonics ==")


def pairF(a, b, J):
    p = 1
    for ai, bi in zip(a, b):
        p *= (1 if ai in J else 0) - (1 if bi in J else 0)
    return p


def tilde(f, j, S):
    return sum(f(set(J)) for J in itertools.combinations(sorted(S), j))


def is_harmonic(f, j, n):
    for U in itertools.combinations(range(n), j - 1):
        Us = set(U)
        if sum(f(Us | {x}) for x in range(n) if x not in Us) != 0:
            return False
    return True


ha, hb = [0, 2, 4, 6], [1, 3, 5, 7]
fH = lambda J: pairF(ha, hb, J)
check("Hamming pair function harmonic of degree 4", is_harmonic(fH, 4, 8))
check("Hamming f~ = f on the blocks", all(tilde(fH, 4, B) == fH(set(B)) for B in ham_blocks))
sH = sum(tilde(fH, 4, B) for B in ham_blocks)
print(f"  Hamming degree-4 sum = {sH}")
check("Hamming degree-4 coefficient = 8", sH == 8)
ga, gb = [0, 2, 4, 6, 8, 10], [1, 3, 5, 7, 9, 11]
fG = lambda J: pairF(ga, gb, J)
t1 = time.time()
check("Golay pair function harmonic of degree 6 (all 42504 5-sets)", is_harmonic(fG, 6, 24))
print(f"  (harmonicity check {time.time() - t1:.1f} s)")
check("Golay f~ = f on the octads", all(tilde(fG, 6, B) == fG(set(B)) for B in octads))
sG = sum(tilde(fG, 6, B) for B in octads)
print(f"  Golay degree-6 sum = {sG}")
check("Golay degree-6 coefficient = 6", sG == 6)


def random_harmonic(j, n, terms=4):
    fs = []
    for _ in range(terms):
        pts = random.sample(range(n), 2 * j)
        c = random.randint(-5, 5)
        fs.append((c, pts[:j], pts[j:]))
    return lambda J: sum(c * pairF(a, b, J) for c, a, b in fs)


# Run 1 of this script built a fresh random function for every block inside the sum (a script bug: the sum was not
# over one harmonic); run 2 fixes one harmonic f per trial. See RUN.md.
def block_sum(f, j, blocks):
    return sum(tilde(f, j, B) for B in blocks)


for j in range(1, 4):
    vals = [block_sum(random_harmonic(j, 8), j, ham_blocks) for _ in range(20)]
    check(f"Hamming: 20 random harmonics of degree {j} sum to 0 on the blocks", all(v == 0 for v in vals))
for j in range(1, 6):
    vals = [block_sum(random_harmonic(j, 24), j, octads) for _ in range(5)]
    check(f"Golay: 5 random harmonics of degree {j} sum to 0 on the octads", all(v == 0 for v in vals))

# ---------- (6) theta map ----------
print("== (6) theta map ==")
QMAX = 40
N = 4 * QMAX + 1
X = [0] * N
Y = [0] * N
for m_ in range(-QMAX - 2, QMAX + 3):
    if 4 * m_ * m_ < N:
        X[4 * m_ * m_] += 1
    if (2 * m_ + 1) ** 2 < N:
        Y[(2 * m_ + 1) ** 2] += 1


def mul(a, b):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(N)]


def pw(a, e):
    r = [1] + [0] * (N - 1)
    for _ in range(e):
        r = mul(r, a)
    return r


X4, Y4 = pw(X, 4), pw(Y, 4)
W8 = [p + 14 * q + s for p, q, s in zip(pw(X, 8), mul(X4, Y4), pw(Y, 8))]
D = mul(mul(X4, Y4), pw([p - q for p, q in zip(X4, Y4)], 4))
G = [p - 42 * q for p, q in zip(pw(W8, 3), D)]
E4 = eisenstein_series_qexp(4, QMAX + 1, normalization='constant')
Dl = delta_qexp(QMAX + 1)
E43 = (E4 ** 3).list()
offdiag = all(W8[k] == 0 and D[k] == 0 and G[k] == 0 for k in range(N) if k % 4)
for lo, hi, inside in [(0, 11, True), (12, QMAX, False)]:
    okE = all(W8[4 * n] == E4[n] for n in range(lo, hi + 1))
    okD = all(D[4 * n] == 16 * Dl[n] for n in range(lo, hi + 1))
    okG = all(G[4 * n] == E43[n] - 672 * Dl[n] for n in range(lo, hi + 1))
    check(f"W8 -> E4, phi24 -> 16 Delta, W_Golay -> E4^3 - 672 Delta for q^{lo}..q^{hi}", okE and okD and okG, inside)
check(f"only powers of q = s^4 up to s^{N - 1}", offdiag, False)
print(f"  Golay theta image: {[G[4 * n] for n in range(6)]} ...")
check("q^1 of the Golay image = 48 = 720 - 672", G[4] == 48 and E43[1] == 720)

# ---------- (7) Ramanujan ----------
print("== (7) Ramanujan's circle ==")
tq = delta_qexp(200)
primes = [p for p in range(2, 200) if all(p % d for d in range(2, int(math.isqrt(p)) + 1))]
for p in [2, 3, 5, 7, 11]:
    t = tq[p]
    print(f"  p={p}: tau={t}, tau^2 <= 4p^11: {t * t <= 4 * p ** 11}, theta_p = {math.acos(t / (2 * p ** 5.5)):.6f}")
check("tau(p)^2 <= 4 p^11 at p = 2, 3, 5, 7, 11", all(tq[p] ** 2 <= 4 * p ** 11 for p in [2, 3, 5, 7, 11]))
check("tau(p)^2 <= 4 p^11 at every prime p < 200", all(tq[p] ** 2 <= 4 * p ** 11 for p in primes), False)
check("tau values match RH.CodeDescent.LTau", [tq[n] for n in range(12)] ==
      [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612])

print()
print(f"stop (inside the Lean range): {STOP if STOP else 'none'}")
print(f"refutations (beyond the Lean range): {REFUTE if REFUTE else 'none'}")
print(f"wall time {time.time() - T0:.1f} s")
