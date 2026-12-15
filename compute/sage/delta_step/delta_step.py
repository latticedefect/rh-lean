# delta_step (2026-12-14). Tom: "put the 24 to 48 delta step in the tree".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_delta_step/RUN.md):
#   QUESTION: (a) in Gleason's ring Z[W8, D], W8 = x^8 + 14x^4y^4 + y^8, D = x^4y^4(x^4 - y^4)^4, is the matrix
#   (A_{4i} of W8^{3(m-j)} D^j), i, j = 0..m, lower unitriangular for m = 1..8, and what is the unique combination with
#   A_0 = 1, A_4 = ... = A_{4m} = 0? Do c_0 = 1, c_1 = -42m hold, is A_{4m+4} > 0, and do the m = 1, 2, 3 coefficient
#   vectors and A-lists equal the Lean's (extC_one/two/three, L24, L48, L72)? (b) Do the weight distributions of the
#   Lean golayGen, extended QR(23) and extended QR(47) (built as the Lean extQRGen p) equal the m = 1, 1, 2 extremal
#   enumerators, with minimum distances 8, 8, 12? (c) With E4 = 1 + 240 sum sigma_3(n) q^n and Sage's delta_qexp, is
#   (q^i of E4^{3(m-j)} Delta^j) lower unitriangular, what is the extremal form 1 + O(q^{m+1}) for m = 1..4, does it
#   equal Sage's Victor Miller basis element f_0 of weight 12m, does dim M_{12m} = m + 1 (m = 1..10), and do the m = 1,
#   2, 3 coefficients equal the Lean's (latExt_one/two/three, LT24, LT48, LT72)? Is the weight-12 form
#   E12 - (65520/691) Delta? (d) With theta_3(2 tau), theta_2(2 tau) as series in s = q^{1/4} to s^123: does W8 give E4
#   and D give 16 Delta to q^29 with only powers of q (the Lean checks to q^11)? Are the images of the extremal
#   enumerators (m = 1, 2, 3) the forms sum 16^j c_j E4^{3(m-j)} Delta^j, do they equal the Lean LI48, LI72, is
#   q^1 = 48m, and is the Golay image minus the Leech form 48 Delta? (e) Construction A of Golay and of QR(47)^ with
#   x.y/2: the numbers of vectors of norm 2 and 4 (PARI qfminim) against the q^1, q^2 coefficients of the images
#   (48, 195408; 96, 4512).
#   HYPOTHESIS: (a) unitriangular for every m <= 8; c = (1, -42), (1, -84, 246), (1, -126, 3015, -4398); A-lists equal the
#   Lean; c_1 = -42m; A_{4m+4} > 0 (759, 17296, 249849, 3217056, ...). (b) Golay and QR(23)^: 1, 759, 2576, 759, 1;
#   QR(47)^: 1, 17296, 535095, 3995376, 7681680, ... (the m = 2 list), d = 12. (c) unitriangular; c = (1, -720),
#   (1, -1440, 125280), (1, -2160, 965520, -27302400); f_0 equal; dimensions m + 1; q^2 = 196560, q^3 = 52416000,
#   q^4 = 6218175600; weight 12 equal. (d) W8 -> E4, D -> 16 Delta to q^29; images equal; q^1 = 48, 96, 144;
#   Golay - Leech = 48 Delta. (e) 48, 195408; 96, 4512.
#   REFUTES (stop, a Lean statement contradicted): any mismatch with a Lean list or vector in (a)-(d); a matrix not
#   unitriangular in (a) or (c) (contradicts genT_uniTri, latGen_uniTri); the theta identities failing below q^12
#   (contradicts theta_gen). Not a stop: (b) failing for QR(47)^ (that identification is the receipt's, not Lean's);
#   the theta identities failing between q^12 and q^29 (the Lean checks only to q^11; the identity itself is cited);
#   (e) differing (the theta map for Construction A is cited).
# Run: sage -python compute/sage/delta_step/delta_step.py > compute/receipts/2026-12-14_delta_step/log.txt
import os
import re
import time
from math import comb

from sage.all import (GF, ZZ, QQ, LinearCode, ModularForms, PolynomialRing, delta_qexp, identity_matrix, matrix,
                      pari, sigma)
from sage.modular.modform.vm_basis import victor_miller_basis

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..", "..", "..")
LEAN = open(os.path.join(ROOT, "Vendor", "Whole", "Dec14", "DeltaStep", "DeltaStep.lean")).read()
LADDER = open(os.path.join(ROOT, "Vendor", "Whole", "Dec14", "CodeLadder", "CodeLadder.lean")).read()
F = GF(2)
STOP = []
SOFT = []


def check(name, ok, detail="", stop=True):
    print(("PASS " if ok else "FAIL ") + name + ("   " + detail if detail else ""), flush=True)
    if not ok:
        (STOP if stop else SOFT).append(name)


def lean_zlist(name):
    m = re.search(r"def " + re.escape(name) + r" : List ℤ := \[(.*?)\]", LEAN, re.S)
    return [int(x) for x in m.group(1).replace("\n", " ").split(",")]


def lean_vec(thm):
    m = re.search(r"theorem " + re.escape(thm) + r"\b.*?= !\[(.*?)\]", LEAN, re.S)
    return [int(x) for x in m.group(1).split(",")]


def lean_matrix(src, name):
    m = re.search(r"def " + re.escape(name) + r"\b[^\n]*:=\s*\n?\s*!!\[(.*?)\]", src, re.S)
    return [[int(x) for x in row.split(",")] for row in m.group(1).split(";")]


def tri_solve(M):
    """The unique c with (M c)_i = [i = 0], M lower unitriangular."""
    n = M.nrows()
    c = []
    for i in range(n):
        c.append((1 if i == 0 else 0) - sum(M[i, j] * c[j] for j in range(i)))
    return c


def unitriangular(M):
    n = M.nrows()
    return all(M[i, i] == 1 for i in range(n)) and all(M[i, j] == 0 for i in range(n) for j in range(i + 1, n))


# ---------------------------------------------------------------- (a) Gleason's ring
print("== (a) codes: W8^{3(m-j)} D^j in degree 24m ==")
R = PolynomialRing(ZZ, ["x", "y"])
x, y = R.gens()
W8 = x ** 8 + 14 * x ** 4 * y ** 4 + y ** 8
D = x ** 4 * y ** 4 * (x ** 4 - y ** 4) ** 4


def coeffA(P, n, t):
    return P.monomial_coefficient(x ** (n - t) * y ** t)


EXT = {}
for m in range(1, 9):
    n = 24 * m
    gens = [W8 ** (3 * (m - j)) * D ** j for j in range(m + 1)]
    M = matrix(ZZ, m + 1, m + 1, lambda i, j: coeffA(gens[j], n, 4 * i))
    c = tri_solve(M)
    P = sum(c[j] * gens[j] for j in range(m + 1))
    A = [coeffA(P, n, t) for t in range(n + 1)]
    lowzero = all(A[t] == 0 for t in range(1, 4 * m + 1))
    only4 = all(A[t] == 0 for t in range(n + 1) if t % 4)
    EXT[m] = (c, P, A)
    check(f"m={m} unitriangular, A0 = 1, A1..A{4*m} = 0, only A_(4i)", unitriangular(M) and A[0] == 1 and lowzero
          and only4)
    check(f"m={m} c0 = 1, c1 = -42m", c[0] == 1 and c[1] == -42 * m, f"c = {c}")
    check(f"m={m} A_(4m+4) = A_{4*m+4} > 0 (Mallows-Sloane, cited)", A[4 * m + 4] > 0, f"{A[4*m+4]}", stop=False)
    check(f"m={m} sum A = 2^(12m)", sum(A) == 2 ** (12 * m))
for m, thm, lst in ((1, "extC_one", "L24"), (2, "extC_two", "L48"), (3, "extC_three", "L72")):
    c, P, A = EXT[m]
    check(f"m={m} Lean {thm} = Sage c", lean_vec(thm) == c, f"{lean_vec(thm)}")
    check(f"m={m} Lean {lst} = Sage A_(4i)", lean_zlist(lst) == [A[4 * i] for i in range(6 * m + 1)],
          f"{[A[4*i] for i in range(6*m+1)]}")

# ---------------------------------------------------------------- (b) codes
print("== (b) Golay, QR(23)^, QR(47)^ against the extremal enumerators ==")


def squares(p):
    return set((t * t) % p for t in range(1, p))


def ext_rows(p, S):
    rows = [[1 if ((j - k) % p) in S else 0 for j in range(p)] for k in range(p)]
    return [r + [sum(r) % 2] for r in rows]


def extremal_dist(m):
    A = EXT[m][2]
    return {t: int(a) for t, a in enumerate(A) if a}


golay = LinearCode(matrix(F, lean_matrix(LADDER, "golayGen")))
CODES = {"Lean golayGen": (golay, 1), "QR(23)^": (LinearCode(matrix(F, ext_rows(23, squares(23)))), 1),
         "QR(47)^": (LinearCode(matrix(F, ext_rows(47, squares(47)))), 2)}
for name, (C, m) in CODES.items():
    t = time.time()
    wd = {i: int(a) for i, a in enumerate(C.weight_distribution()) if a}
    d = min(i for i in wd if i > 0)
    ok = wd == extremal_dist(m)
    check(f"{name} weight distribution = extremal m={m}", ok, f"{wd}", stop=(name != "QR(47)^"))
    check(f"{name} minimum distance = 4m + 4 = {4*m+4}", d == 4 * m + 4, f"d = {d}, {time.time()-t:.1f} s",
          stop=(name != "QR(47)^"))
ham6 = W8 ** 6
check("control: Hamming^6 (W8^6) is not extremal at 48", coeffA(ham6, 48, 4) != 0,
      f"A4 = {coeffA(ham6, 48, 4)}", stop=False)

# ---------------------------------------------------------------- (c) modular forms
print("== (c) lattices: E4^{3(m-j)} Delta^j in weight 12m ==")
PREC = 31
S = PolynomialRing(QQ, "q")
q = S.gen()


def trunc(f, N=PREC):
    return S([f[i] for i in range(N)])


E4 = 1 + 240 * sum(sigma(k, 3) * q ** k for k in range(1, PREC))
DL = S(list(delta_qexp(PREC)))
E12 = 1 + QQ(65520) / 691 * sum(sigma(k, 11) * q ** k for k in range(1, PREC))
LAT = {}
for m in range(1, 5):
    gens = [trunc(E4 ** (3 * (m - j)) * DL ** j) for j in range(m + 1)]
    M = matrix(QQ, m + 1, m + 1, lambda i, j: gens[j][i])
    c = tri_solve(M)
    f = trunc(sum(c[j] * gens[j] for j in range(m + 1)))
    LAT[m] = (c, f)
    vm = victor_miller_basis(12 * m, PREC)[0]
    check(f"m={m} unitriangular, extremal = Victor Miller f_0 of weight {12*m} to q^{PREC-1}",
          unitriangular(M) and all(f[i] == vm[i] for i in range(PREC)), f"c = {c}")
    print(f"     m={m}: q^0..q^6 = {[f[i] for i in range(7)]}")
for m in range(1, 11):
    check(f"dim M_{12*m}(SL2Z) = {m+1}", ModularForms(1, 12 * m).dimension() == m + 1)
check("weight 12: extremal = E12 - (65520/691) Delta to q^30", trunc(E12 - QQ(65520) / 691 * DL) == LAT[1][1])
for m, thm, lst in ((1, "latExt_one", "LT24"), (2, "latExt_two", "LT48"), (3, "latExt_three", "LT72")):
    c, f = LAT[m]
    check(f"m={m} Lean {thm} c = Sage c", lean_vec(thm) == c, f"{lean_vec(thm)}")
    check(f"m={m} Lean {lst} = Sage q^0..q^11", lean_zlist(lst) == [f[i] for i in range(12)])
check("kissing numbers: q^2 = 196560 (24), q^3 = 52416000 (48), q^4 = 6218175600 (72)",
      LAT[1][1][2] == 196560 and LAT[2][1][3] == 52416000 and LAT[3][1][4] == 6218175600,
      f"{LAT[1][1][2]}, {LAT[2][1][3]}, {LAT[3][1][4]}; 48-dim q^4 = {LAT[2][1][4]}")

# ---------------------------------------------------------------- (d) the theta map
print("== (d) the theta map x = theta_3(2 tau), y = theta_2(2 tau), in s = q^(1/4) ==")
NS = 4 * PREC  # s^0 .. s^(4 PREC - 1)
Ss = PolynomialRing(ZZ, "s")
s = Ss.gen()
X = sum(s ** (4 * k * k) for k in range(-6, 7) if 4 * k * k < NS)
Y = sum(s ** ((2 * k + 1) ** 2) for k in range(-6, 6) if (2 * k + 1) ** 2 < NS)


def strunc(f):
    return Ss([f[i] for i in range(NS)])


def sdiv4(f):
    """The q-series of an s-series with only powers s^(4k), or None."""
    if any(f[i] != 0 for i in range(NS) if i % 4):
        return None
    return S([f[4 * k] for k in range(PREC)])


def ev(P):
    """Evaluate a homogeneous enumerator at (X, Y), truncated."""
    out = Ss(0)
    for (a, b), cf in P.dict().items():
        out += cf * strunc(X ** a * Y ** b)
    return strunc(out)


W8q = sdiv4(ev(W8))
Dq = sdiv4(ev(D))
check(f"W8(theta3, theta2) = E4, only powers of q, to q^{PREC-1}", W8q is not None and W8q == trunc(E4))
check(f"D(theta3, theta2) = 16 Delta, only powers of q, to q^{PREC-1}", Dq is not None and Dq == trunc(16 * DL))
for m, lst in ((1, None), (2, "LI48"), (3, "LI72")):
    c, P, A = EXT[m]
    img = sdiv4(ev(P))
    pred = trunc(sum(16 ** j * c[j] * E4 ** (3 * (m - j)) * DL ** j for j in range(m + 1)))
    check(f"m={m} image of the extremal enumerator = sum 16^j c_j E4^(3(m-j)) Delta^j to q^{PREC-1}",
          img is not None and img == pred, f"q^0..q^5 = {[img[i] for i in range(6)]}")
    check(f"m={m} image q^1 = 48m = {48*m}, extremal lattice q^1 = 0", img[1] == 48 * m and LAT[m][1][1] == 0)
    if lst:
        check(f"m={m} Lean {lst} = image q^0..q^11", lean_zlist(lst) == [img[i] for i in range(12)])
    if m == 1:
        check(f"Golay image - Leech = 48 Delta to q^{PREC-1}", trunc(img - LAT[1][1]) == trunc(48 * DL))
img2 = sdiv4(ev(EXT[2][1]))
check("48: image q^2 = 4 C(48,2), q^3 = 2^12 A12 + 8 C(48,3)",
      img2[2] == 4 * comb(48, 2) and img2[3] == 2 ** 12 * 17296 + 8 * comb(48, 3), f"{img2[2]}, {img2[3]}")
img3 = sdiv4(ev(EXT[3][1]))
check("72: image q^4 = 2^16 A16 + 16 C(72,4) + 2*72",
      img3[4] == 2 ** 16 * 249849 + 16 * comb(72, 4) + 144, f"{img3[4]}")

# ---------------------------------------------------------------- (e) Construction A shells
print("== (e) Construction A with x.y/2: vectors of norm 2 and 4 (PARI qfminim) ==")


def constrA_gram(basis_rows, n):
    Mz = matrix(ZZ, [[int(t) for t in r] for r in basis_rows] + list(2 * identity_matrix(ZZ, n)))
    H = Mz.echelon_form()
    B = matrix(ZZ, [r for r in H.rows() if not r.is_zero()])
    return B * B.transpose() / 2


for name, (C, m), targets in (("Lean golayGen", CODES["Lean golayGen"], (48, 195408)),
                               ("QR(47)^", CODES["QR(47)^"], (96, 4512))):
    t = time.time()
    G = constrA_gram(C.generator_matrix().echelon_form().rows(), C.length())
    res = pari(G).qfminim(4, 10 ** 7)
    Vs = res[2].sage()  # columns: one of each pair +-v with v.G.v <= 4
    counts = {}
    for k in range(Vs.ncols()):
        v = Vs.column(k)
        nrm = v * G * v
        counts[nrm] = counts.get(nrm, 0) + 2
    got = (counts.get(2, 0), counts.get(4, 0))
    check(f"{name} Construction A: norm 2, norm 4 = {targets}", got == targets, f"{got}, {time.time()-t:.1f} s",
          stop=False)

print()
print("stops:", STOP if STOP else "none")
print("soft failures:", SOFT if SOFT else "none")
print(f"wall time {time.time() - T0:.1f} s")
