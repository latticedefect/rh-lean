"""leech_lattice — 2026-12-14.

From the ported Sphere-Packing generator matrix `leechGeneratorMatrixInt` (M) and the tree's `golayGen`:
  1. the Gram matrix G = M Mᵀ / 8: integral, even, det 1;
  2. minimum norm and the number of minimal vectors (PARI qfminim);
  3. an isometry with Conway's construction of the Leech lattice from Sage's own extended Golay code (PARI qfisom);
  4. the code read off the all-even vectors of √8 Λ, and a coordinate permutation σ onto rowCode golayGen;
  5. the integer certificates the Lean tie checks with `decide +kernel` (N = 8 M⁻¹, the mod-4 column-span certificate,
     the Gram inverse and its upper half).
Run from the repository root:  sage -python compute/sage/leech_lattice/leech_lattice.py
Writes the Lean literals to compute/receipts/2026-12-14_leech_lattice/lean_literals.txt.
"""
import re
import sys
import time

from sage.all import (ZZ, QQ, GF, Integers, matrix, vector, identity_matrix, codes, LinearCode, pari, Permutation)

T0 = time.time()
ROOT = "."
OUT = "compute/receipts/2026-12-14_leech_lattice/"


def parse_int_rows(text, name, start_pat):
    i = text.index(start_pat)
    body = text[i:]
    j = body.index("]\n\n") if "]\n\n" in body else len(body)
    rows = re.findall(r"!\[([-0-9,\s]+)\]", body[: j + 1])
    return [[int(x) for x in r.split(",")] for r in rows]


# 1. the generator matrix, read from the ported Lean file
defs = open(ROOT + "/Vendor/Whole/Dec14/LeechLattice/SP/Dim24/LeechLattice/Defs.lean").read()
blk = defs[defs.index("def leechGeneratorMatrixInt"):]
blk = blk[: blk.index("\n  ]") + 4]
rows = re.findall(r"!\[([-0-9,\s]+)\]", blk)
M = matrix(ZZ, [[int(x) for x in r.split(",")] for r in rows])
assert M.nrows() == 24 and M.ncols() == 24
print("M: 24 x 24, det M =", M.det(), "= 2^36:", M.det() == 2 ** 36)

# the tree's golayGen, read from CodeLadder.lean
cl = open(ROOT + "/Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean").read()
g = cl[cl.index("def golayGen : Matrix (Fin 12) (Fin 24) (ZMod 2) :="):]
g = g[g.index("!![") + 3: g.index("]")]
grows = [[int(x) for x in r.split(",")] for r in g.split(";")]
Gg = matrix(GF(2), grows)
assert Gg.nrows() == 12 and Gg.ncols() == 24

# 2. Gram, evenness, determinant
MMt = M * M.transpose()
assert all(x % 8 == 0 for x in MMt.list())
G = MMt / 8
G = G.change_ring(ZZ)
print("Gram G = M Mᵀ / 8 integral: True; det G =", G.det())
print("G even (all diagonal entries even):", all(G[i, i] % 2 == 0 for i in range(24)))
print("G symmetric positive definite:", G.is_symmetric() and G.change_ring(QQ).is_positive_definite())

# 3. minimum and minimal vectors
q2 = pari(G).qfminim(2, 300000, 2)
print("nonzero vectors of norm <= 2:", q2[0])
q4 = pari(G).qfminim(4, 300000, 2)
# PARI: q[0] counts every vector (v and -v); the columns of q[2] list one of each pair
print("nonzero vectors of norm <= 4:", q4[0], "; columns listed (one per pair ±v):", matrix(ZZ, q4[2]).ncols() if q4[0] else 0)
print("minimum norm:", q4[1])

# 4. an independent Leech lattice: Conway's construction from Sage's own Golay code
C_sage = codes.GolayCode(GF(2))
gens = []
for w in C_sage.basis():
    gens.append([2 * int(x) for x in w])
for i in range(24):
    for j in range(i + 1, 24):
        v = [0] * 24
        v[i] = 4
        v[j] = 4
        gens.append(v)
        v = [0] * 24
        v[i] = 4
        v[j] = -4
        gens.append(v)
gens.append([-3] + [1] * 23)
H = matrix(ZZ, gens).echelon_form()
H = H.matrix_from_rows(range(H.rank()))
assert H.nrows() == 24
G2 = (H * H.transpose()) / 8
G2 = G2.change_ring(ZZ)
print("Sage-built Leech (Sage's GolayCode, Conway's construction): det", G2.det(),
      "even", all(G2[i, i] % 2 == 0 for i in range(24)), "nonzero vectors of norm <= 4:", pari(G2).qfminim(4, 0, 2)[0])
t = time.time()
iso = pari.qfisom(G2, G)
U = matrix(ZZ, iso)
ok_iso = (U.transpose() * G * U == G2) or (U * G * U.transpose() == G2) or (U.transpose() * G2 * U == G)
print("qfisom(G_sage, G) found an isometry:", ok_iso, "(%.1f s)" % (time.time() - t))

# 5. the code read off the all-even vectors: x/2 mod 2 over a basis of the even sublattice
#    (x mod 2 = c_23 · 1, so the even part is spanned by rows 0..22 and 2·row 23)
evenGens = [M.row(i) for i in range(23)] + [2 * M.row(23)]
assert all(all(x % 2 == 0 for x in v) for v in evenGens)
CL = matrix(GF(2), [[(x // 2) % 2 for x in v] for v in evenGens])
CL = CL.echelon_form()
CL = CL.matrix_from_rows(range(CL.rank()))
codeL = LinearCode(CL)
print("Leech code: [n, k, d] =", [codeL.length(), codeL.dimension(), codeL.minimum_distance()])
print("Leech code weight distribution:", [(i, c) for i, c in enumerate(codeL.weight_distribution()) if c])
codeT = LinearCode(Gg)
print("tree golayGen code: [n, k, d] =", [codeT.length(), codeT.dimension(), codeT.minimum_distance()])
eq, perm = codeT.is_permutation_equivalent(codeL, algorithm="verbose")
print("permutation equivalent:", eq)
# find sigma with  w' in codeL  <=>  w' ∘ sigma^{-1} in codeT, i.e. codeL = { w ∘ sigma : w in codeT },
# (w ∘ sigma)_j = w_{sigma(j)}: golayLeech = golayGen.submatrix id sigma.
perm = Permutation(perm)
best = None
for cand in [perm, perm.inverse()]:
    s = [cand(j + 1) - 1 for j in range(24)]
    Gp = matrix(GF(2), [[Gg[i, s[j]] for j in range(24)] for i in range(12)])
    if LinearCode(Gp) == codeL or Gp.row_space() == CL.row_space():
        best = s
        break
assert best is not None
sigma = best
sinv = [sigma.index(j) for j in range(24)]
Gp = matrix(GF(2), [[Gg[i, sigma[j]] for j in range(24)] for i in range(12)])
print("sigma (golayLeech i j = golayGen i (sigma j)):", sigma)
print("row space of golayGen ∘ sigma = Leech code:", Gp.row_space() == CL.row_space())

# 6. the even part as 2 · {y : y mod 2 ∈ C', Σ y ≡ 0 mod 4}: certificates
Minv = M.change_ring(QQ).inverse()
N = (8 * Minv)
assert all(x in ZZ for x in N.list())
N = N.change_ring(ZZ)
print("N = 8 M⁻¹ integral:", True, "; M N = 8 I:", M * N == 8 * identity_matrix(ZZ, 24),
      "; N M = 8 I:", N * M == 8 * identity_matrix(ZZ, 24))
GpZ = matrix(ZZ, [[int(Gp[i, j]) for j in range(24)] for i in range(12)])
P = (2 * GpZ.transpose()).augment(matrix(ZZ, 24, 1, [1] * 24))   # 24 x 13


def certificate(X, Y):
    """Integer A, K with Y = X A + 4 K (columns of Y in the Z/4 column span of X)."""
    Z4 = Integers(4)
    Xb = matrix(Z4, X)
    Yb = matrix(Z4, Y)
    Ab = Xb.solve_right(Yb)
    A = matrix(ZZ, [[int(a) for a in r] for r in Ab.rows()])
    R = Y - X * A
    assert all(x % 4 == 0 for x in R.list())
    K = R / 4
    return A, K.change_ring(ZZ)


A, K = certificate(P, N)
B, K2 = certificate(N, P)
print("N = P A + 4K:", N == P * A + 4 * K, "; P = N B + 4K':", P == N * B + 4 * K2)

# a brute-force control of the even-part statement on random vectors
import random
random.seed(14)
ok = 0
for _ in range(20000):
    y = vector(ZZ, [random.randint(-3, 3) for _ in range(24)])
    lhs = all(x % 8 == 0 for x in (2 * y) * N)
    w = vector(GF(2), [int(a) % 2 for a in y])
    rhs = (w in Gp.row_space()) and (sum(y) % 4 == 0)
    ok += (lhs == rhs)
# and on vectors built to lie in the set
for _ in range(2000):
    c = vector(GF(2), [random.randint(0, 1) for _ in range(12)])
    w = c * Gp
    y = vector(ZZ, [int(a) + 2 * random.randint(-2, 2) for a in w])
    if sum(y) % 4 != 0:
        y[0] += 2
    lhs = all(x % 8 == 0 for x in (2 * y) * N)
    ok += lhs
print("random control of `2y ∈ √8Λ ⟺ y mod 2 ∈ C' ∧ 4 | Σy`:", ok, "of", 22000, "agree")

# Gram inverse and upper half (for the Lean `det_isUnit`, `gram_even`)
Ginv = G.inverse().change_ring(ZZ)
Uh = matrix(ZZ, 24, 24, lambda i, j: G[i, j] if i < j else (G[i, i] // 2 if i == j else 0))
assert G == Uh + Uh.transpose()

# norm-32 vector counts in √8 Λ by shape (from the minimal vectors)
mv = q4[2]
MV = matrix(ZZ, mv).transpose()            # one row per pair ±v (coefficient vectors)
X = MV * M                                 # coordinates in √8 Λ
shapes = {}
for r in X.rows():
    key = tuple(sorted(abs(int(x)) for x in r))
    shapes[key] = shapes.get(key, 0) + 2
for k, v in sorted(shapes.items(), key=lambda kv: -kv[1]):
    print("shape", dict((a, k.count(a)) for a in set(k)), ":", v)

# write the Lean literals
def lean_mat(Mx, ty="ℤ"):
    rows_ = [", ".join(str(int(x)) for x in r) for r in Mx.rows()]
    return "!![" + ";\n     ".join(rows_) + "]"


with open(OUT + "lean_literals.txt", "w") as f:
    f.write("sigma := " + str(sigma) + "\n")
    f.write("sigmaInv := " + str(sinv) + "\n\n")
    f.write("golayLeech (ZMod 2):\n" + lean_mat(GpZ) + "\n\n")
    f.write("leechN :\n" + lean_mat(N) + "\n\n")
    f.write("certA (13x24):\n" + lean_mat(A) + "\n\n")
    f.write("certK (24x24):\n" + lean_mat(K) + "\n\n")
    f.write("certB (24x13):\n" + lean_mat(B) + "\n\n")
    f.write("certK2 (24x13):\n" + lean_mat(K2) + "\n\n")
    f.write("leechGram:\n" + lean_mat(G) + "\n\n")
    f.write("leechGramInv:\n" + lean_mat(Ginv) + "\n\n")
    f.write("leechGramU:\n" + lean_mat(Uh) + "\n")
print("Lean literals written to", OUT + "lean_literals.txt")
print("max |entry|: N", max(abs(x) for x in N.list()), "A", max(abs(x) for x in A.list()),
      "K", max(abs(x) for x in K.list()), "B", max(abs(x) for x in B.list()), "K'", max(abs(x) for x in K2.list()),
      "Ginv", max(abs(x) for x in Ginv.list()))
print("wall time %.1f s" % (time.time() - T0))
