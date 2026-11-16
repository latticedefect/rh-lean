"""Certificate generator for the letter's claims 1.37 and 1.46 (`8_letter_to_send.md` lines 270-280, 313-320):
the indefinite form [x, y] = <x, S y>, S = Pi^(1/2) B Pi^(-1/2), at level 167 has inertia (8, 7), split 7/6 on the
Frobenius-even 13-space and 1/1 on the Frobenius-odd (golden) plane.

The form is congruent to y -> y^T M y with M = diag(mass167) * brandt167 (mass167 = 12/|Aut| is proportional to Pi),
so the certificate is an integer matrix R with R^T M R diagonal and an integer matrix Sinv with R * Sinv = diag(c),
c nonzero. Columns 0..12 of R are Frobenius-invariant, columns 13, 14 are Frobenius-odd. Lean checks every identity
(`TurokLetter167.lean`); this script only produces the witnesses. Exact rational arithmetic, no floating point.

Run: /usr/bin/python3 -I inertia_cert.py  (writes inertia_cert.lean.txt next to this file)
"""
from fractions import Fraction as F
from math import lcm
import os

B = [
    [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]]  # RH.Connect.BrandtGolden.brandt167, verbatim
mass = [3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6]  # RH.Connect.BrandtGolden.mass167, verbatim
N = 15
frob = list(range(N)); frob[4], frob[6], frob[7], frob[8] = 6, 4, 8, 7  # swap 4 6 * swap 7 8

M = [[mass[i] * B[i][j] for j in range(N)] for i in range(N)]
assert all(M[i][j] == M[j][i] for i in range(N) for j in range(N)), "M not symmetric"

def mul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]
def T(X):
    return [list(r) for r in zip(*X)]

# Q: Frobenius-even basis (e_i, i fixed; e4+e6; e7+e8), then the golden vectors gold1 = e4-e6, gold2 = e7-e8.
cols = []
for i in range(N):
    if frob[i] == i:
        cols.append([1 if k == i else 0 for k in range(N)])
cols.append([1 if k in (4, 6) else 0 for k in range(N)])
cols.append([1 if k in (7, 8) else 0 for k in range(N)])
cols.append([1 if k == 4 else (-1 if k == 6 else 0) for k in range(N)])
cols.append([1 if k == 7 else (-1 if k == 8 else 0) for k in range(N)])
Q = T(cols)
G = mul(mul(T(Q), M), Q)
assert all(G[i][j] == 0 for i in range(13) for j in range(13, 15)), "even and odd blocks not orthogonal"

def ldl_cert(Gb):
    """Return integer P (upper triangular, nonzero diagonal) with P^T Gb P diagonal, by symmetric elimination."""
    n = len(Gb)
    A = [[F(x) for x in r] for r in Gb]
    P = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    for k in range(n):
        if A[k][k] == 0:
            # bring a nonzero diagonal from below by adding column/row j to k (keeps triangular shape: j > k)
            j = next((j for j in range(k + 1, n) if A[k][j] != 0), None)
            if j is None:
                continue
            t = F(1) if A[j][j] + 2 * A[k][j] != 0 else F(-1)
            for r in range(n):
                P[r][k] += t * P[r][j]
            for r in range(n):
                A[r][k] += t * A[r][j]
            for c in range(n):
                A[k][c] += t * A[j][c]
            assert A[k][k] != 0
        for j in range(k + 1, n):
            if A[k][j] == 0:
                continue
            f = A[k][j] / A[k][k]
            for r in range(n):
                P[r][j] -= f * P[r][k]
            for r in range(n):
                A[r][j] -= f * A[r][k]
            for c in range(n):
                A[j][c] -= f * A[k][c]
    # P is not upper triangular after a pivot fix (column k picked up column j > k); report and keep it general.
    scale = [lcm(*[P[r][c].denominator for r in range(n)]) for c in range(n)]
    Pi = [[int(P[r][c] * scale[c]) for c in range(n)] for r in range(n)]
    D = mul(mul(T(Pi), Gb), Pi)
    assert all(D[i][j] == 0 for i in range(n) for j in range(n) if i != j), "not diagonal"
    return Pi, [D[i][i] for i in range(n)]

Pe, de = ldl_cert([r[:13] for r in G[:13]])
Po, do = ldl_cert([r[13:] for r in G[13:]])
Pfull = [[0] * N for _ in range(N)]
for i in range(13):
    for j in range(13):
        Pfull[i][j] = Pe[i][j]
for i in range(2):
    for j in range(2):
        Pfull[13 + i][13 + j] = Po[i][j]
R = mul(Q, Pfull)
d = de + do
assert mul(mul(T(R), M), R) == [[d[i] if i == j else 0 for j in range(N)] for i in range(N)]

# integer right inverse up to a diagonal: Sinv = adj-free exact inverse scaled column-wise
def inverse(X):
    n = len(X)
    A = [[F(X[i][j]) for j in range(n)] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]
Rinv = inverse(R)
cs = [lcm(*[Rinv[r][c].denominator for r in range(N)]) for c in range(N)]
Sinv = [[int(Rinv[r][c] * cs[c]) for c in range(N)] for r in range(N)]
assert mul(R, Sinv) == [[cs[i] if i == j else 0 for j in range(N)] for i in range(N)]

even_pos = sum(1 for x in de if x > 0); even_neg = sum(1 for x in de if x < 0)
odd_pos = sum(1 for x in do if x > 0); odd_neg = sum(1 for x in do if x < 0)
print("diagonal d =", d)
print("Frobenius-even: (+%d, -%d); Frobenius-odd: (+%d, -%d); total (+%d, -%d)" %
      (even_pos, even_neg, odd_pos, odd_neg, even_pos + odd_pos, even_neg + odd_neg))
print("column scales of R^-1:", cs)

def lean_mat(X):
    return "!![" + ";\n    ".join(", ".join(str(x) for x in r) for r in X) + "]"
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "inertia_cert.lean.txt")
with open(out, "w") as f:
    f.write("def certR : Matrix (Fin 15) (Fin 15) ℤ :=\n  " + lean_mat(R) + "\n\n")
    f.write("def certS : Matrix (Fin 15) (Fin 15) ℤ :=\n  " + lean_mat(Sinv) + "\n\n")
    f.write("def certD : Fin 15 → ℤ := ![" + ", ".join(map(str, d)) + "]\n\n")
    f.write("def certC : Fin 15 → ℤ := ![" + ", ".join(map(str, cs)) + "]\n")
print("wrote", out)
