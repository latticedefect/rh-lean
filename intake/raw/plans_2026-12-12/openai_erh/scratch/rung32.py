# Data for the rank-32 rung (Tom: "Rank-32 rung"). Two codes of length 32:
#  - the doubling side RM(2,5): coordinates x = 0..31 read as points of F_2^5 (bits), words the polynomials of degree <= 2;
#  - the Frobenius side, the extended quadratic-residue code on P^1(F_31): coordinate j < 31 is j in F_31, coordinate 31 is
#    infinity.
# For each: 16 generators (bitmasks), a Construction A basis B (systematic rows lifted to 0/1, and 2e_j off the pivots), the
# Gram matrix G = B B^T / 2, its integral inverse, U with G = U + U^T, and the reduction witness W (red B = W gen).
# Then the split test: property P = "for every three coordinates, every minimum word through them contains one common fourth
# coordinate". Check P for RM(2,5) over all minimum words, and give a counterexample certificate for the QR code.
import itertools, json, sys
from fractions import Fraction

N = 32
def popcount(w): return bin(w).count("1")

def rm25_gens():
    rows = []
    for k in range(3):
        for S in itertools.combinations(range(5), k):
            rows.append(sum(1 << x for x in range(32) if all((x >> i) & 1 for i in S)))
    return rows

def qr31_gens():
    p = 31
    Q = {(x * x) % p for x in range(1, p)}
    Nn = set(range(1, p)) - Q
    rows = []
    for t in range(p):
        S = {(t + x) % p for x in (Nn | {0})}
        w = sum(1 << j for j in S)
        if len(S) % 2: w |= 1 << p
        rows.append(w)
    rows.append((1 << 32) - 1)
    # reduce to an independent set of 16
    basis = []
    for v in rows:
        r = v
        for b in basis:
            r = min(r, r ^ b)
        if r:
            basis.append(v) if False else None
            basis.append(r)
    # basis now independent (reduced forms); keep them
    assert len(basis) == 16
    return basis

def systematic(gens):
    # row reduce over F_2 to reduced echelon form; return rows (bitmasks), pivots, and transform T with sys_i = xor of gens by T[i]
    rows = [(g, 1 << i) for i, g in enumerate(gens)]
    pivots = []
    r = 0
    for col in range(N):
        piv = next((i for i in range(r, len(rows)) if rows[i][0] >> col & 1), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][0] >> col & 1:
                rows[i] = (rows[i][0] ^ rows[r][0], rows[i][1] ^ rows[r][1])
        pivots.append(col); r += 1
    assert r == 16
    return rows, pivots

def inv(M):
    n = len(M); A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [v / pv for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [[A[i][n + j] for j in range(n)] for i in range(n)]

def data(gens):
    rows, pivots = systematic(gens)
    nonpiv = [c for c in range(N) if c not in pivots]
    B, W = [], []
    for (w, t) in rows:
        B.append([(w >> x) & 1 for x in range(N)])
        W.append([(t >> j) & 1 for j in range(16)])
    for c in nonpiv:
        B.append([2 * int(x == c) for x in range(N)])
        W.append([0] * 16)
    G2 = [[sum(B[i][x] * B[j][x] for x in range(N)) for j in range(N)] for i in range(N)]
    assert all(v % 2 == 0 for row in G2 for v in row)
    G = [[v // 2 for v in row] for row in G2]
    Gi = inv(G)
    assert all(v.denominator == 1 for row in Gi for v in row)
    Gi = [[int(v) for v in row] for row in Gi]
    assert all(G[i][i] % 2 == 0 for i in range(N))
    U = [[G[i][j] if i < j else (G[i][i] // 2 if i == j else 0) for j in range(N)] for i in range(N)]
    P = [[sum(B[i][x] * sum(Gi[i][j] * B[j][y] for j in range(N)) for i in range(N)) for y in range(N)] for x in range(N)]
    assert P == [[2 * int(x == y) for y in range(N)] for x in range(N)]
    # generators pairwise orthogonal
    assert all(popcount(a & b) % 2 == 0 for a in gens for b in gens)
    return dict(gens=gens, B=B, G=G, Ginv=Gi, U=U, W=W)

def all_words(gens):
    words = [0]
    for g in gens:
        words += [w ^ g for w in words]
    return words

rm, qr = rm25_gens(), qr31_gens()
out = {"rm": data(rm), "qr": data(qr)}

# split: property P
def minwords(gens): return [w for w in all_words(gens) if popcount(w) == 8]
RMmin, QRmin = minwords(rm), minwords(qr)
print("min words:", len(RMmin), len(QRmin))
# RM: every minimum word is affinely closed
closed = all(all(((w >> (x ^ y ^ z)) & 1) for x in range(32) if w >> x & 1 for y in range(32) if w >> y & 1 for z in range(32) if w >> z & 1) for w in RMmin)
print("RM(2,5) minimum words affinely closed:", closed)
# QR: a triple with no common fourth point; certificate words (as 16-bit combination masks over qr gens)
allq = all_words(qr)
idx = {w: m for m, w in enumerate(allq)}   # m in the order of all_words: bit j of m = generator j? check below
def combo(m):
    w = 0
    for j in range(16):
        if m >> j & 1: w ^= qr[j]
    return w
# rebuild index with explicit masks
idx = {}
for m in range(1 << 16):
    idx.setdefault(combo(m), m)
found = None
for tri in itertools.combinations(range(32), 3):
    T = sum(1 << t for t in tri)
    thr = [w for w in QRmin if w & T == T]
    common = (1 << 32) - 1
    for w in thr: common &= w
    if thr and common == T:
        cert = {}
        for wpt in range(32):
            if wpt in tri: continue
            u = next(w for w in thr if not (w >> wpt & 1))
            cert[wpt] = idx[u]
        found = (tri, cert); break
print("QR triple with no common fourth point:", found[0] if found else None)
out["qr_triple"] = list(found[0]); out["qr_cert"] = [found[1][w] if w in found[1] else 0 for w in range(32)]
json.dump(out, open(sys.argv[1], "w"))
print("ok")
