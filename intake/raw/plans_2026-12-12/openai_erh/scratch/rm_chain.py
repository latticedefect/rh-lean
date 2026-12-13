# Quick test (Tom: "a single black hole is just 01/01 then two z2, and all the way up to e8 and higher").
# The Reed-Muller chain RM(r, m) of length 2^m (RM(1, m): the rows of the m-fold tensor power of the 2x2 character table of Z/2,
# with their complements). For each (r, m): dimension, minimum weight, whether every word has weight divisible by 4
# (doubly even), whether the code equals its dual (self-dual), and so whether Construction A gives an even unimodular lattice.
import itertools, sys

def monomials(m, r):
    return [S for k in range(r + 1) for S in itertools.combinations(range(m), k)]

def rm_basis(r, m):
    pts = list(itertools.product([0, 1], repeat=m))
    rows = []
    for S in monomials(m, r):
        w = 0
        for j, x in enumerate(pts):
            if all(x[i] for i in S):
                w |= 1 << j
        rows.append(w)
    return rows

def span(rows):
    words = {0}
    for g in rows:
        words |= {w ^ g for w in words}
    return words

def dot(a, b):
    return bin(a & b).count("1") % 2

for m in range(1, 8):
    for r in range(0, m + 1):
        B = rm_basis(r, m)
        k = len(B)
        n = 2 ** m
        if k > 20:
            words = None
        else:
            words = span(B)
        selforth = all(dot(a, b) == 0 for a in B for b in B)
        selfdual = selforth and 2 * k == n
        if words is not None:
            wts = sorted({bin(w).count("1") for w in words})
            dmin = min(x for x in wts if x > 0) if len(wts) > 1 else 0
            de = all(x % 4 == 0 for x in wts)
        else:
            dmin, de = 2 ** (m - r), None
        if selfdual or (m <= 4):
            print(f"RM({r},{m}) length {n} dim {k} dmin {dmin} doubly_even {de} self_dual {selfdual}")
