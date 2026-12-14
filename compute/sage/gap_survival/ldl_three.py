# ldl_three (2026-12-14): the q = 3 Ramanujan certificate of RH.GapSurvival (L3, D3).
# N3 = 83 M (12 - B3^2) + 4 m m^T, M = diag(mass167), exact LDL^T over Q without pivoting.
# Reads B3_167 and mass167 from the tree; prints L3 and D3 in Lean syntax.
# Run: sage -python compute/sage/gap_survival/ldl_three.py
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def block(path, head, opener):
    t = (ROOT / path).read_text()
    i = t.index(head)
    j = t.index(opener, i) + len(opener)
    return t[j:t.index("]", j)]


B3 = [[int(x) for x in r.split(",")] for r in block("Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean", "def B3_167 ", "!![").split(";")]
m = [int(x) for x in block("Definitions/Def_RH_Thesis_Ramanujan167.lean", "def mass167 ", "![").split(",")]
n = 15
BB = [[sum(B3[i][k] * B3[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
N = [[F(83) * m[i] * ((12 if i == j else 0) - BB[i][j]) + 4 * m[i] * m[j] for j in range(n)] for i in range(n)]
L = [[F(0)] * n for _ in range(n)]
D = [F(0)] * n
for j in range(n):
    D[j] = N[j][j] - sum(L[j][k] ** 2 * D[k] for k in range(j))
    L[j][j] = F(1)
    for i in range(j + 1, n):
        s = N[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
        assert D[j] != 0 or s == 0
        L[i][j] = s / D[j] if D[j] != 0 else F(0)
assert all(sum(L[i][k] * D[k] * L[j][k] for k in range(n)) == N[i][j] for i in range(n) for j in range(n))
assert all(d >= 0 for d in D)


def fmt(x):
    return str(x.numerator) if x.denominator == 1 else "(%d/%d)" % (x.numerator, x.denominator)


print("L3 = !![" + ";\n  ".join(", ".join(fmt(L[i][j]) for j in range(n)) for i in range(n)) + "]")
print("D3 = ![" + ", ".join(fmt(d) for d in D) + "]")
