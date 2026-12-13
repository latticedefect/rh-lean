# Quick computation for ConstructionE8.lean: the Construction A lattice of the rung-3 code (coordinates x = 0..7, read as the
# bits of x; words x -> a.x + b mod 2), its roots (vectors with sum of squares 4), simple roots for a generic functional,
# an ordering whose Gram matrix (half the dot product) is Mathlib's CartanMatrix.E8, and the matrices the Lean proof checks.
import itertools
from fractions import Fraction

def bit(k, x): return (x >> k) & 1
def word(a, b, x): return (sum(bit(k, a) * bit(k, x) for k in range(3)) + b) % 2
words = {tuple(word(a, b, x) for x in range(8)) for a in range(8) for b in range(2)}
assert len(words) == 16

roots = []
for x in range(8):
    for s in (2, -2):
        v = [0] * 8; v[x] = s; roots.append(tuple(v))
for w in words:
    S = [x for x in range(8) if w[x]]
    if len(S) == 4:
        for signs in itertools.product((1, -1), repeat=4):
            v = [0] * 8
            for x, s in zip(S, signs): v[x] = s
            roots.append(tuple(v))
assert len(roots) == 240

f = [1, 3.1, 9.7, 28.3, 81.9, 243.7, 731.3, 2187.1]
pos = [r for r in roots if sum(c * fi for c, fi in zip(r, f)) > 0]
posset = set(pos)
simple = [r for r in pos if not any(tuple(a - b for a, b in zip(r, s)) in posset for s in pos if s != r)]
assert len(simple) == 8

E8 = [[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
      [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]]
def half_dot(u, v): return sum(a * b for a, b in zip(u, v)) // 2
order = None
for perm in itertools.permutations(range(8)):
    if all(half_dot(simple[perm[i]], simple[perm[j]]) == E8[i][j] for i in range(8) for j in range(8)):
        order = perm; break
assert order is not None
B = [simple[order[i]] for i in range(8)]          # B[i] = i-th simple root, a vector over coordinates 0..7
print("roots i -> vector:")
for i, r in enumerate(B): print(i, r)

# inverse of E8 (integral)
def inv(M):
    n = len(M); A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [v / pv for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fct = A[r][c]; A[r] = [a - fct * b for a, b in zip(A[r], A[c])]
    return [[A[i][n + j] for j in range(n)] for i in range(n)]
Einv = inv(E8)
assert all(v.denominator == 1 for row in Einv for v in row)
Einv = [[int(v) for v in row] for row in Einv]
print("E8 inverse:"); [print(row) for row in Einv]
# checks: B^T B = 2 E8 is the Gram condition; B Einv B^T = 2 I on coordinates
G = [[sum(B[i][x] * B[j][x] for x in range(8)) for j in range(8)] for i in range(8)]
assert G == [[2 * e for e in row] for row in E8]
P = [[sum(B[i][x] * sum(Einv[i][j] * B[j][y] for j in range(8)) for i in range(8)) for y in range(8)] for x in range(8)]
assert P == [[2 * int(x == y) for y in range(8)] for x in range(8)]
# each simple root reduces mod 2 to a word: give (a, b)
for i, r in enumerate(B):
    red = tuple(v % 2 for v in r)
    ab = [(a, b) for a in range(8) for b in range(2) if tuple(word(a, b, x) for x in range(8)) == red]
    print("root", i, "mod 2 = word", ab[0])
print("all checks passed")
