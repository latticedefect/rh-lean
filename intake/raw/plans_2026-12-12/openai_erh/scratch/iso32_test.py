# Quick test (Tom: "Test lattice isometry"): are the Construction A lattices of RM(2,5) and of the extended QR code on
# P^1(F_31) isometric? Weight distributions of both codes; the norm-2 vectors (sum of squares 4) of Construction A are
# +-2e_i plus +-1 on the weight-4 words, so with no weight-4 words both root systems are the frame 32 A1 (64 roots),
# and an isometry is a signed permutation, which would make the codes equivalent (Split32.rank32_codes_differ: they are not).
# Also: the basis of 16 QR words used by Isometry32.lean, and the matrix V with qrGen = V * basis.
import itertools, json, sys
from collections import Counter
MONOS = [()] + [(i,) for i in range(5)] + list(itertools.combinations(range(5), 2))
rm = [sum(1 << x for x in range(32) if all((x >> i) & 1 for i in S)) for S in MONOS]
sq = {(y * y) % 31 for y in range(31)}
qr = [sum(1 << x for x in range(31) if ((x - t) % 31 == 0 or ((x - t) % 31) not in sq)) for t in range(31)] + [(1 << 32) - 1]
def span(rows):
    ws = {0}
    for g in rows: ws |= {w ^ g for w in ws}
    return ws
for name, rows in (("RM(2,5)", rm), ("QR(31)", qr)):
    W = span(rows)
    print(name, "words", len(W), "weights", dict(sorted(Counter(bin(w).count("1") for w in W).items())))
# independent QR basis (greedy, original rows kept), and V
basis, piv = [], {}   # piv: leading bit -> reduced vector
for g in qr:
    r = g
    while r:
        hb = r.bit_length() - 1
        if hb in piv: r ^= piv[hb]
        else: break
    if r:
        piv[r.bit_length() - 1] = r; basis.append(g)
assert len(basis) == 16
def combo(target):
    for m in range(1 << 16):
        w = 0
        for j in range(16):
            if m >> j & 1: w ^= basis[j]
        if w == target: return m
V = [combo(g) for g in qr]
json.dump({"qrBasis": basis, "V": V}, open(sys.argv[1], "w"))
print("QR basis (16 of the generator rows):", [qr.index(b) for b in basis])
