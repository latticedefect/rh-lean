# code_ladder (2026-12-14). Tom: "Yes, build both" (the code ladder in the tree).
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_code_ladder/RUN.md):
#   QUESTION: Re-derived in Sage, do the statements of RH.CodeLadder hold? (a) weight distributions of Hamming,
#   Hamming^2, Hamming^3, d16+, Golay (Sage's own Golay code, checked equal to the Lean golayGen code); (b) Duursma's
#   zeta polynomial by Sage's zeta_polynomial() against the Lean coefficient lists, and the MDS decomposition with the
#   Lean formula; (c) the code RH: |T|^2 of every zero; Hamming^3's real zero in (0.518, 0.519); the mu = 1/T + 2T
#   reductions and the five Golay roots in the Lean brackets; (d) Construction A: det of the 1/2-form and the number of
#   vectors with x.x = 4 for E8^k (k = 1, 2, 3), d16+, Golay, and the Lean Golay certificate; (e) the cited theta map
#   W(theta3(2t), theta2(2t)) against E4, E4^2, E4^3, E4^3 - 672 Delta, and phi24 -> 16 Delta, to q^30.
#   HYPOTHESIS: every check holds exactly; Golay has 48 vectors with x.x = 4, E8^k 240k, d16+ 480; every |T|^2 is 1/2
#   except two real zeros of Hamming^3.
#   REFUTES (stop): any mismatch in (a)-(d); a zero of Hamming, Hamming^2, Golay off |T|^2 = 1/2; no sign change of
#   Hamming^3's P on (0.518, 0.519); a Golay root of R outside its bracket. A mismatch in (e) refutes only the
#   docstring's cited correspondence.
# Run: sage -python compute/sage/code_ladder/code_ladder.py > compute/receipts/2026-12-14_code_ladder/log.txt
import os
import re
import time

from sage.all import (GF, QQ, ZZ, ComplexField, LinearCode, PolynomialRing, PowerSeriesRing, QuadraticForm,
                      RealField, binomial, block_diagonal_matrix, codes, identity_matrix, matrix, sigma)

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "..", "..", "Vendor", "Whole", "Dec14", "CodeLadder", "CodeLadder.lean")
SRC = open(LEAN).read()
F = GF(2)
STOP = []


def check(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name + ("   " + detail if detail else ""))
    if not ok:
        STOP.append(name)


def lean_matrix(name):
    """The literal !![...] after `def name ... :=` in the Lean file, as a list of integer rows."""
    m = re.search(r"def " + re.escape(name) + r"\b[^\n]*:=\s*\n?\s*!!\[(.*?)\]", SRC, re.S)
    body = m.group(1)
    return [[int(x) for x in row.split(",")] for row in body.split(";")]


def lean_list(name):
    m = re.search(r"def " + re.escape(name) + r"\b[^\n]*:=\s*\n?\s*!?\[(.*?)\]", SRC, re.S)
    return [int(x) for x in m.group(1).replace("\n", " ").split(",")]


def lean_zeta(theorem):
    """The coefficient list in `theorem <name> : IsDuursma ... D [c0, c1, ...]`."""
    m = re.search(r"theorem " + re.escape(theorem) + r"\s*:\s*IsDuursma\s+(?:\([^)]*\)|\S+)\s+(\d+)\s+(\d+)\s+\[(.*?)\]",
                  SRC, re.S)
    return int(m.group(1)), int(m.group(2)), [int(x) for x in m.group(3).replace("\n", " ").split(",")]


# ---------------------------------------------------------------- the codes, from the Lean literals
ham = matrix(F, lean_matrix("hamGen"))
d16 = matrix(F, lean_matrix("d16Gen"))
golay_lean = matrix(F, lean_matrix("golayGen"))
golay_sage = codes.GolayCode(F, extended=True)
check("Lean golayGen spans Sage's extended Golay code",
      LinearCode(golay_lean).generator_matrix().row_space() == golay_sage.generator_matrix().row_space())
masks = lean_list("golayMask")
check("golayMask = rows of golayGen as bit masks",
      masks == [sum(int(golay_lean[i, j]) << j for j in range(24)) for i in range(12)])
CODES = {
    "Hamming": (ham, 4),
    "Hamming^2": (block_diagonal_matrix([ham, ham]), 4),
    "Hamming^3": (block_diagonal_matrix([ham, ham, ham]), 4),
    "d16+": (d16, 4),
    "Golay": (golay_lean, 8),
}
LEAN_DIST = {  # the Lean functions hamA, ham2A, ham3A, golayA (d16_wcount uses ham2A)
    "Hamming": {0: 1, 4: 14, 8: 1},
    "Hamming^2": {0: 1, 4: 28, 8: 198, 12: 28, 16: 1},
    "Hamming^3": {0: 1, 4: 42, 8: 591, 12: 2828, 16: 591, 20: 42, 24: 1},
    "d16+": {0: 1, 4: 28, 8: 198, 12: 28, 16: 1},
    "Golay": {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1},
}

print("== (a) weight distributions ==")
for name, (G, d) in CODES.items():
    C = LinearCode(G)
    n, k = C.length(), C.dimension()
    wd = C.weight_distribution()
    lean = [LEAN_DIST[name].get(t, 0) for t in range(n + 1)]
    selfdual = (G * G.transpose()).is_zero() and 2 * k == n
    doubly = all(t % 4 == 0 for t, a in enumerate(wd) if a)
    check(f"{name}: [n, k, d] = [{n}, {k}, {C.minimum_distance()}], self-dual {selfdual}, doubly even {doubly}",
          selfdual and doubly and C.minimum_distance() == d)
    check(f"{name}: weight distribution {dict((t, a) for t, a in enumerate(wd) if a)} = Lean", wd == lean)

# ---------------------------------------------------------------- (b) Duursma
print("== (b) Duursma zeta polynomials ==")
R = PolynomialRing(QQ, "T")
Tv = R.gen()


def mdsA(n, s, w):
    """The Lean mdsA: 1 at w = 0, 0 for 0 < w < s, C(n,w) sum_j (-1)^j C(w-1,j) 2^(w-s-j) for w >= s."""
    if w == 0:
        return 1
    if w < s:
        return 0
    return binomial(n, w) * sum((-1) ** j * binomial(w - 1, j) * 2 ** (w - s - j) for j in range(w - s + 1))


ZETA = {"Hamming": "ham_duursma", "Hamming^2": "ham2_duursma", "Golay": "golay_duursma", "Hamming^3": "ham3_duursma"}
PZ = {}
for name, thm in ZETA.items():
    G, _ = CODES[name]
    C = LinearCode(G)
    n = C.length()
    P = C.zeta_polynomial()
    d_lean, D, c = lean_zeta(thm) if thm != "ham3_duursma" else (None, None, None)
    if thm == "ham3_duursma":
        D = int(re.search(r"theorem ham3_duursma\s*:\s*IsDuursma \(hamPow 3\) 4 (\d+) ham3Coeffs", SRC).group(1))
        d_lean = 4
        c = lean_list("ham3Coeffs")
    Plean = sum(QQ(ci) * Tv ** i for i, ci in enumerate(c)) / D
    PZ[name] = Plean
    check(f"{name}: Sage zeta_polynomial = Lean (sum c_i T^i)/{D}", P == Plean, f"P = {P}")
    wd = C.weight_distribution()
    dec = all(D * wd[w] == sum(c[i] * mdsA(n, d_lean + i, w) for i in range(len(c))) for w in range(n + 1))
    check(f"{name}: D A_w = sum_i c_i mdsA(n, d+i, w) for all w <= {n}", dec)
    g = P.degree() // 2
    Kf = R.fraction_field()
    feq = Kf(Tv) ** (2 * g) * P(1 / (2 * Kf(Tv))) * 2 ** g == Kf(P)
    check(f"{name}: P(1) = 1, functional equation P(T) = P(1/(2T)) 2^g T^(2g), g = {g}", P(1) == 1 and feq)

# ---------------------------------------------------------------- (c) zeros
print("== (c) zeros of P ==")
CF = ComplexField(200)
RF = RealField(200)
for name, P in PZ.items():
    roots = P.change_ring(CF).roots(multiplicities=False)
    absq = sorted(RF(abs(r) ** 2) for r in roots)
    on = [abs(a - RF(1) / 2) < RF(10) ** -40 for a in absq]
    print(f"  {name}: deg {P.degree()}, |T|^2 of zeros: " + ", ".join(f"{float(a):.12f}" for a in absq))
    if name == "Hamming^3":
        off = [a for a, o in zip(absq, on) if not o]
        reals = P.change_ring(RF).roots(multiplicities=False)
        print(f"    real zeros {[f'{float(r):.15f}' for r in reals]}, sigma = -log2 T = "
              f"{[f'{float(-r.log(2)):.12f}' for r in reals]}, lambda = 1/T + 2T = "
              f"{[f'{float(1 / r + 2 * r):.12f}' for r in reals]}")
        check("Hamming^3: exactly two zeros off |T|^2 = 1/2, both real", len(off) == 2 and len(reals) == 2)
        lo, hi = QQ(518) / 1000, QQ(519) / 1000
        check("Hamming^3: P(0.518) > 0 > P(0.519) (sign change in the Lean bracket)", P(lo) > 0 > P(hi),
              f"P(0.518) = {float(P(lo)):.6e}, P(0.519) = {float(P(hi)):.6e}")
        lam = [1 / r + 2 * r for r in reals if lo < r < hi][0]
        check("Hamming^3: lambda in (2 sqrt 2, 3), the window", RF(8).sqrt() < lam < 3, f"lambda = {float(lam):.12f}")
    else:
        check(f"{name}: every zero on |T|^2 = 1/2", all(on))

# mu reductions
S = PolynomialRing(QQ, "mu")
mu = S.gen()
K = R.fraction_field()
Rg = 13 * mu ** 5 + 78 * mu ** 4 + 130 * mu ** 3 - 118 * mu - 36
R2 = (mu + 2) * (mu ** 2 - 2 * mu - 2) * (mu ** 2 + 2 * mu - 2)
m_of_T = 1 / K(Tv) + 2 * K(Tv)
check("Golay: 12597 P(T) = T^5 R(1/T + 2T)", K(Tv) ** 5 * Rg(m_of_T) == 12597 * PZ["Golay"])
check("Hamming^2: 65 P(T) = T^5 (mu + 2)(mu^2 - 2mu - 2)(mu^2 + 2mu - 2)", K(Tv) ** 5 * R2(m_of_T) == 65 * PZ["Hamming^2"])
check("Hamming: 5 P(T) = T (mu + 2)", K(Tv) * (m_of_T + 2) == 5 * PZ["Hamming"])
groots = sorted(Rg.change_ring(RF).roots(multiplicities=False))
brackets = [(QQ(-14) / 5, QQ(-5) / 2), (QQ(-5) / 2, -2), (-2, -1), (-1, 0), (0, 1)]
check("Golay R: five real roots, one in each Lean bracket",
      len(groots) == 5 and all(a < r < b for r, (a, b) in zip(groots, brackets)),
      ", ".join(f"{float(r):.12f}" for r in groots))
check("Golay R: every root has lambda^2 <= 8", all(r ** 2 <= 8 for r in groots))

# ---------------------------------------------------------------- (d) Construction A
print("== (d) Construction A ==")


def basisA(G):
    n = G.ncols()
    M = G.change_ring(ZZ).stack(2 * identity_matrix(ZZ, n))
    return M.echelon_form().matrix_from_rows(range(n))


for name, G in [("E8 (Hamming)", ham), ("E8^2", block_diagonal_matrix([ham, ham])),
                ("E8^3", block_diagonal_matrix([ham, ham, ham])), ("d16+", d16), ("Golay", golay_lean)]:
    B = basisA(G)
    M = B * B.transpose()
    n = G.ncols()
    det_half = M.det() / 2 ** n
    roots = QuadraticForm(ZZ, M).representation_number_list(3)[2]
    even = all(M[i, i] % 4 == 0 for i in range(n))
    print(f"  {name}: rank {n}, det of 1/2-form {det_half}, even {even}, vectors with x.x = 4: {roots}")
    expected = {"E8 (Hamming)": 240, "E8^2": 480, "E8^3": 720, "d16+": 480, "Golay": 48}[name]
    check(f"{name}: unimodular, even, {expected} vectors of norm 2", det_half == 1 and even and roots == expected)
gB = matrix(ZZ, lean_matrix("golayB"))
gG = matrix(ZZ, lean_matrix("golayG"))
gGi = matrix(ZZ, lean_matrix("golayGinv"))
check("Lean golay certificate: B B^T = 2G, Ginv G = 1, B^T Ginv B = 2, det G = 1",
      gB * gB.transpose() == 2 * gG and gGi * gG == 1 and gB.transpose() * gGi * gB == 2 and gG.det() == 1)
check("Lean golayB spans Construction A of golayGen", gB.echelon_form() == basisA(golay_lean).echelon_form())

# ---------------------------------------------------------------- (e) theta map (cited)
print("== (e) theta map W(theta3(2t), theta2(2t)) ==")
N = 30
PSu = PowerSeriesRing(QQ, "u", default_prec=4 * N + 4)
u = PSu.gen()
x = sum(u ** (4 * m * m) for m in range(-6, 7)).add_bigoh(4 * N + 4)
y = sum(u ** ((2 * m + 1) ** 2) for m in range(-7, 7)).add_bigoh(4 * N + 4)
PSq = PowerSeriesRing(QQ, "q", default_prec=N + 1)
q = PSq.gen()
E4 = 1 + 240 * sum(sigma(m, 3) * q ** m for m in range(1, N + 1))
Delta = (q * __import__("functools").reduce(lambda a, b: a * b, [(1 - q ** m) ** 24 for m in range(1, N + 1)])).add_bigoh(N + 1)


def to_q(s):
    co = s.padded_list(4 * N + 4)
    ok = all(co[i] == 0 for i in range(4 * N + 1) if i % 4)
    return ok, PSq([co[4 * i] for i in range(N + 1)]).add_bigoh(N + 1)


W8 = x ** 8 + 14 * x ** 4 * y ** 4 + y ** 8
phi24 = x ** 4 * y ** 4 * (x ** 4 - y ** 4) ** 4
Wg = x ** 24 + 759 * x ** 16 * y ** 8 + 2576 * x ** 12 * y ** 12 + 759 * x ** 8 * y ** 16 + y ** 24
for label, ser, target in [("W8 -> E4", W8, E4), ("W8^2 -> E4^2", W8 ** 2, E4 ** 2), ("W8^3 -> E4^3", W8 ** 3, E4 ** 3),
                           ("phi24 -> 16 Delta", phi24, 16 * Delta), ("W_Golay -> E4^3 - 672 Delta", Wg, E4 ** 3 - 672 * Delta)]:
    ok, sq = to_q(ser)
    check(f"theta: {label} to q^{N}", ok and sq == target.add_bigoh(N + 1), f"first terms {sq.padded_list(4)}")

print()
print(f"stops: {STOP if STOP else 'none'}")
print(f"wall time {time.time() - T0:.1f} s")
