"""golay_basis (quick test; Tom: "Build the Golay cell"): the extended binary Golay code on the 24 points of a Golay cell,
built from three extended Hamming codes by Turyn's construction (the code-side form of E8^3 -> Leech), and a +-1 orthogonal
basis of R^24 made of Golay codewords (the Paley Hadamard matrix of order 24 from the quadratic residues mod 23, whose rows
span the extended quadratic-residue code, i.e. the Golay code), carried onto the Turyn coordinates by a permutation
equivalence.  Points: block k in {0, 1, 2} times the 8 divisors of 30 (exponent vectors in F_2^3, order 1,2,3,5,6,10,15,30).
Output: golay_basis.json (the 24 x 24 +-1 matrix, rows orthogonal, each row a codeword pattern in Turyn coordinates).
Usage: sage -python golay_basis.sage.py"""
from sage.all import *
import itertools, json

pts = [(0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]   # d = 1,2,3,5,6,10,15,30 over (2,3,5)
F = GF(2)
def rm13(points):
    rows = [[1]*8] + [[p[i] for p in points] for i in range(3)]
    return LinearCode(matrix(F, rows))
H = rm13(pts)
assert H.minimum_distance() == 4 and H.dimension() == 4
Hset = set(tuple(c) for c in H)
# H' = pi(H) with H ∩ H' = {0, 1}
best = None
for perm in itertools.permutations(range(8)):
    Hp = set(tuple(c[perm[i]] for i in range(8)) for c in Hset)
    if len(Hp & Hset) == 2:
        best = perm; break
assert best is not None
Hp_rows = [[r[best[i]] for i in range(8)] for r in H.generator_matrix().rows()]
Hp = LinearCode(matrix(F, Hp_rows))
# Turyn: {(a + x, b + x, a + b + x) : a, b in H, x in H'}
gens = []
for r in H.generator_matrix().rows():
    gens.append(list(r) + [0]*8 + list(r))            # a
    gens.append([0]*8 + list(r) + list(r))            # b
for r in Hp.generator_matrix().rows():
    gens.append(list(r) * 3)                           # x
T = LinearCode(matrix(F, gens))
print("Turyn code:", T.length(), T.dimension(), "min distance", T.minimum_distance())
# Paley H24 from quadratic residues mod 23 (q = 23 = 3 mod 4: H = I + S, S skew)
q = 23
chi = lambda a: 0 if a % q == 0 else (1 if pow(a, (q - 1)//2, q) == 1 else -1)
S = matrix(ZZ, q + 1, q + 1, 0)
for j in range(1, q + 1): S[0, j] = 1; S[j, 0] = -1
for i in range(q):
    for j in range(q): S[i + 1, j + 1] = chi(j - i)
Hd = identity_matrix(ZZ, q + 1) + S
assert Hd * Hd.transpose() == (q + 1) * identity_matrix(ZZ, q + 1)
# normalise so the first row is all +1 and read rows as 0/1 words (+1 -> 0, -1 -> 1)
D1 = diagonal_matrix(ZZ, [Hd[0, j] for j in range(q + 1)])
Hn = Hd * D1
words = [[0 if Hn[i, j] == 1 else 1 for j in range(q + 1)] for i in range(q + 1)]
Q = LinearCode(matrix(F, words).row_space().basis_matrix())
print("Paley-row code:", Q.length(), Q.dimension(), "min distance", Q.minimum_distance())
ok, perm = T.is_permutation_equivalent(Q, algorithm="verbose")
print("permutation equivalent:", ok)
# perm maps T's coordinates to Q's: carry the Paley rows to Turyn coordinates
pm = [perm(i + 1) - 1 for i in range(24)]
Tset = set(tuple(c) for c in T)
basis = []
for i in range(q + 1):
    w = [words[i][pm[j]] for j in range(24)]
    if tuple(w) not in Tset:
        w2 = [words[i][j] for j in range(24)]
        winv = [0]*24
        for j in range(24): winv[pm[j]] = words[i][j]
        w = winv
    basis.append(w)
inT = sum(1 for w in basis if tuple(w) in Tset)
M = matrix(ZZ, [[1 - 2*b for b in w] for w in basis])
print("rows in the Turyn code:", inT, "of 24; M M^T = 24 I:", M * M.transpose() == 24 * identity_matrix(ZZ, 24))
json.dump({"points": [[k, list(p)] for k in range(3) for p in pts], "hamming_perm": list(best),
           "basis_pm1": [[int(v) for v in row] for row in M.rows()], "turyn_dim": int(T.dimension()),
           "turyn_min_distance": int(T.minimum_distance())}, open("golay_basis.json", "w"))
