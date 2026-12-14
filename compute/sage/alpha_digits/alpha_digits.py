# alpha_digits (2026-12-14). Tom: "Yes, build them".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_alpha_digits/RUN.md):
#   QUESTION: Do the statements of RH.AlphaDigits (Vendor/Whole/Dec14/AlphaDigits/AlphaDigits.lean) hold when every
#   object is rebuilt in Sage from the tree's sources? (1) the invariants of B2(167): sigma_k (k <= 16), H, n_c,
#   N_B6 = Tr T_64, the golden plane B V = V G, r, b, the rhs; (2) the corner matrix A rebuilt from the functionals of
#   g(z) = sum c_k z^k, det A, the LU and left-inverse certificates, the unique solution c, delta; (3) the fixed point:
#   P = charpoly B2(167), F(x) = (x - 122 - delta) P(x) - x P'(x), its degree, irreducibility over Q, its real roots
#   above 3, beta* to 60 digits by two routes (roots of F; iteration of the eigenvalue map), the Lean window and the
#   two kernel certificates lo_cert, hi_cert recomputed with exact fractions.
#   HYPOTHESIS: every check holds; F has degree 16, is irreducible, and has exactly one real root above 3, inside
#   (137.035999083999997850019, 137.035999083999997850020).
#   REFUTES: any mismatch between a Lean statement and its Sage value; det A != -768; A c != rhs; more than one real
#   root of F above 3, or none in the window; a certificate inequality false in exact arithmetic. Stop (a Lean statement
#   contradicted): any of these.
#   NODES: (none)
# Run: sage -python compute/sage/alpha_digits/alpha_digits.py > compute/receipts/2026-12-14_alpha_digits/log.txt
import time
from fractions import Fraction
from pathlib import Path

from sage.all import QQ, ZZ, ComplexField, GaussianIntegers, PolynomialRing, RealField, matrix, vector

T0 = time.time()
ROOT = Path(__file__).resolve().parents[3]
LEAN = "Vendor/Whole/Dec14/AlphaDigits/AlphaDigits.lean"
FAIL = []


def check(name, ok):
    print(f"  [{'ok' if ok else 'FAIL'}] {name}")
    if not ok:
        FAIL.append(name)


def lean_block(path, head, opener, closer="]"):
    text = (ROOT / path).read_text()
    i = text.index(head)
    j = text.index(opener, i) + len(opener)
    k = text.index(closer, j)
    return text[j:k]


def parse_matrix(body):
    return [[QQ(Fraction(x.strip())) for x in r.split(",")] for r in body.split(";")]


def parse_vec(body):
    return [QQ(Fraction(x.strip())) for x in body.split(",")]


B = matrix(ZZ, parse_matrix(lean_block("Definitions/Def_RH_Thesis_Framework_Brandt.lean", "def B167 ", "!![")))
V = matrix(ZZ, parse_matrix(lean_block(LEAN, "def goldenV ", "!![")))
G = matrix(ZZ, parse_matrix(lean_block(LEAN, "def goldenG ", "!![")))
Lc = matrix(QQ, parse_matrix(lean_block(LEAN, "def Lcert ", "!![")))
Uc = matrix(QQ, parse_matrix(lean_block(LEAN, "def Ucert ", "!![")))
Ml = matrix(ZZ, parse_matrix(lean_block(LEAN, "def leftInv ", "!![")))
A_lean = matrix(ZZ, parse_matrix(lean_block(LEAN, "theorem cornerA_eq ", "!![")))
c_lean = vector(ZZ, parse_vec(lean_block(LEAN, "def digits ", "![")))
lo = QQ(137035999083999997850019) / 10**21
hi = QQ(137035999083999997850020) / 10**21
print("== inputs read from the tree ==")
print(f"  B2(167): {B.nrows()}x{B.ncols()}, row sums {sorted(set(B * vector([1] * 15)))}")
print(f"  digits (Lean): {list(c_lean)}")

print("== (1) the invariants of B2(167) ==")
sig = [(B**k).trace() for k in range(17)]
sig_lean = [15, 4, 50, 34, 278, 284, 1844, 2440, 13342, 21454, 101710, 190513, 804644, 1697726, 6551518, 15148994,
            54582398]
print(f"  sigma_0..16 = {sig}")
check("sigma_values", sig == sig_lean)
H = 15
n_c = sum(B[0])
check("photon B 1 = 3 . 1", B * vector([1] * 15) == vector([3] * 15) and n_c == 3)
T = [matrix.identity(ZZ, 15), B]
for k in range(5):
    T.append(B * T[-1] - 2 * T[-2])
NB6 = T[6].trace()
print(f"  N_B6 = Tr T_64 = {NB6}")
check("NB6 = 144", NB6 == 144)
R = PolynomialRing(QQ, "x")
x = R.gen()
P = B.charpoly("x").change_ring(QQ)
P = R(P)
fac = P.factor()
print(f"  charpoly = {fac}")
Q12 = P // ((x - 3) * (x**2 + x - 1))
check("P = (x - 3)(x^2 + x - 1) Q12, Q12 irreducible", P == (x - 3) * (x**2 + x - 1) * Q12 and Q12.is_irreducible()
      and Q12.degree() == 12)
# Post hoc (added for the third run, not in the proposal). LMFDB, fetched 2026-12-14 through the LMFDB connector,
# entered here as constants:
#   SELECT hecke_orbit_code, p, charpoly_factorization FROM mf_hecke_charpolys
#     WHERE hecke_orbit_code IN (33554599, 4503599660925095) AND p = 2
#   33554599 = 167.2.a.a (dim 2), 4503599660925095 = 167.2.a.b (dim 12); coefficients constant term first.
LMFDB_T2 = {"167.2.a.a": [-1, 1, 1],
            "167.2.a.b": [9, 120, -205, -433, 363, 447, -277, -189, 103, 33, -17, -2, 1]}
Pa, Pb = R(LMFDB_T2["167.2.a.a"]), R(LMFDB_T2["167.2.a.b"])
print(f"  LMFDB T_2 charpolys: 167.2.a.a {Pa}, 167.2.a.b {Pb}")
check("charpoly B2(167) = (x - 3) * LMFDB T_2(167.2.a.a) * LMFDB T_2(167.2.a.b)", P == (x - 3) * Pa * Pb)
check("golden plane: B V = V G, rank 2", B * V == V * G and V.rank() == 2)
check("G^2 + G - 1 = 0, (B^2 + B - 1) V = 0", G**2 + G - 1 == 0 and (B**2 + B - 1) * V == 0)
r = G.trace()
b = abs(r**2 - 8)
print(f"  r = {r}, b = |r^2 - 8| = {b}, disc(G) = {r**2 - 4 * G.det()}")
check("r = -1 = trace of the golden roots", r == -1 and sum(rt for rt, m in (x**2 + x - 1).roots(RealField(80))) + 1 < 1e-20)
check("b = 7", b == 7)
S, ZA = 5, 12
s1, s2, s3 = sig[1], sig[2], sig[3]
rhs = vector(ZZ, [2**S, s1 * s3 + 1 - H, n_c**S, -(S**s1), -(ZA**2 + 1), -n_c * b**2, s1 * b, -(S**3)])
print(f"  rhs = {list(rhs)}")
check("rhs = (32, 122, 243, -625, -145, -147, 28, -125)", list(rhs) == [32, 122, 243, -625, -145, -147, 28, -125])
check("backbone 137 = NB6 - b = s1 s3 + 1; ZA^2 = NB6", NB6 - b == 137 and s1 * s3 + 1 == 137 and ZA**2 == NB6)

print("== (2) the corner matrix and the digits ==")
Rz = PolynomialRing(ZZ, "z")
z = Rz.gen()
GI = GaussianIntegers()
I = GI.gen(1)


def corner(c):
    g = sum(c[k] * z ** (k + 1) for k in range(8))
    dg = g.derivative()
    gi = sum(GI(c[k]) * I ** (k + 1) for k in range(8))
    return [g(1), g(-1), dg(1), dg(-1), gi.real(), gi.imag(),
            sum(c[k] for k in range(8) if (k + 1) % 3 == 1), sum(c[k] for k in range(8) if (k + 1) % 3 == 2)]


A = matrix(ZZ, [corner([1 if j == k else 0 for j in range(8)]) for k in range(8)]).transpose()
print(A)
check("A from the corner functionals = cornerA_eq", A == A_lean)
check("det A = -768", A.det() == -768)
print(f"  Smith diagonal of A: {A.smith_form()[0].diagonal()}")
Asw = A.change_ring(QQ)
Asw.swap_rows(4, 5)
prod_U = 1
for t in Uc.diagonal():
    prod_U *= t
check("LU: A with rows 5, 6 swapped = Lcert Ucert; L unit lower, U upper; prod diag U = 768",
      Asw == Lc * Uc and all(Lc[i, j] == 0 for i in range(8) for j in range(i + 1, 8))
      and all(Lc[i, i] == 1 for i in range(8)) and all(Uc[i, j] == 0 for i in range(8) for j in range(i))
      and prod_U == 768)
check("left inverse M A = 768 I, M rhs = 768 c", Ml * A == 768 * matrix.identity(ZZ, 8) and Ml * rhs == 768 * c_lean)
c = A.solve_right(rhs)
print(f"  unique solution of A c = rhs: {list(c)}")
check("A c = rhs has the Lean digits as its solution", c == c_lean and A * c_lean == rhs)
check("corner(c) = rhs", corner(list(c_lean)) == list(rhs))
delta = sum(QQ(c_lean[k]) / 240 ** (k + 1) for k in range(8))
print(f"  delta = {delta} = {RealField(200)(delta)}")
check("delta = 22747610304954587/5503765708800000000, 0 < delta < 1/200",
      delta == QQ(22747610304954587) / 5503765708800000000 and 0 < delta < QQ(1) / 200)
s1b = s1 - n_c - r
L8 = (G**8).trace()
route2 = [s1b // 2, -s1b, s1**2, -s1 * s1b, -(s2 + L8), s1 * s3 + 1 - 2 * n_c * s1, S * b, -s1b * (n_c * s1 + 1)]
print(f"  sigma1^(b) = {s1b} (= trace of Q12 roots: {-Q12[11]}), L8 = {L8}; Route 2 digits {route2}")
check("Route 2 = digits; sigma1^(b) = Q12 root sum", route2 == list(c_lean) and s1b == -Q12[11])
check("digit sums 32, 24404, 77, -45", sum(c_lean) == 32 and sum(t**2 for t in c_lean) == 24404
      and c_lean[1] + c_lean[3] + c_lean[5] + c_lean[7] == 77 and c_lean[0] + c_lean[2] + c_lean[4] + c_lean[6] == -45)

print("== (3) the fixed point ==")
F = (x - 122 - delta) * P - x * P.derivative()
Fz = (F * 5503765708800000000)
print(f"  F = (x - 122 - delta) P - x P': degree {F.degree()}, (240^8/2) F integral: {all(t in ZZ for t in Fz.list())}")
check("deg F = 16, irreducible over Q", F.degree() == 16 and F.is_irreducible())
RF = RealField(400)
real_roots = [t for t, m in F.roots(RF)]
above = [t for t in real_roots if t > 3]
print(f"  real roots of F: {len(real_roots)}; above 3: {len(above)}")
bstar = above[0]
print(f"  beta* (roots of F)        = {bstar.str(digits=60)}")
lam = [t for t, m in P.roots(RF)]
check("P has 15 real roots, all in [-3, 3]", len(lam) == 15 and max(abs(t) for t in lam) <= 3)
f = lambda beta: 137 + RF(delta) + sum(t / (beta - t) for t in lam)
it = RF(137)
# Second run: 20 iterations (|f'| = 2.5e-4, error ~ 1e-72) could not meet the 1e-100 tolerance; 40 can.
for _ in range(40):
    it = f(it)
print(f"  beta* (40 iterations of f) = {it.str(digits=60)}")
check("one real root above 3; iteration agrees to 1e-100", len(above) == 1 and abs(it - bstar) < RF(10)**-100)
check("beta* in the Lean window (lo, hi)", RF(lo) < bstar < RF(hi))
print(f"  beta* - lo = {(bstar - RF(lo)).n(20)}, hi - beta* = {(RF(hi) - bstar).n(20)}")
check("F(lo) < 0 < F(hi) exactly", F(lo) < 0 < F(hi))
fp = -sum(t / (bstar - t)**2 for t in lam)
print(f"  f'(beta*) = {fp.n(30)}")


def trunc(beta, N):
    return 137 + delta + sum(QQ(sig[k + 1]) / beta ** (k + 1) for k in range(N))


lo_margin = trunc(lo, 15) - lo
hi_margin = hi - trunc(hi, 15) - QQ(sig[16]) / (hi**15 * (hi - 3))
print(f"  lo_cert margin = {RealField(60)(lo_margin)}, hi_cert margin = {RealField(60)(hi_margin)}")
check("lo_cert, hi_cert hold in exact arithmetic", lo_margin > 0 and hi_margin > 0)
tail = sum(t**16 / (RF(lo)**15 * (RF(lo) - t)) for t in lam)
print(f"  tail T_15(lo) = {tail.n(20)} (bound sigma16/(lo^15 (lo - 3)) = {RealField(30)(QQ(sig[16]) / (lo**15 * (lo - 3)))})")
check("thesis window 137.03599908399999 < beta* < 137.035999084",
      RF(QQ(13703599908399999) / 10**14) < bstar < RF(QQ(137035999084) / 10**9))
print("== comparison with data (stated, not used) ==")
for name, val, unc in [("CODATA 2018", "137.035999084", "0.000000021"), ("CODATA 2022", "137.035999177", "0.000000021")]:
    d = bstar - RF(val)
    print(f"  {name} {val}({unc[-2:]}): beta* - value = {d.n(20)} = {(d / RF(unc)).n(10)} standard uncertainties")
print(f"== {len(FAIL)} failures ==")
for t in FAIL:
    print("  FAIL:", t)
print(f"wall time {time.time() - T0:.1f} s")
