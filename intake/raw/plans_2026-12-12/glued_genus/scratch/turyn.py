# Copied 2026-12-12 unchanged below this line from another session's scratchpad (/private/tmp/claude-501/s/824713970963/scratchpad/turyn.py), read end to end before copying; rerun output in turyn.out.
"""Glue three copies of the [8,4,4] Hamming code (your hammingGens) two ways:
side by side (the E8^3 code) and with Turyn's twist, and compare weight distributions."""
from itertools import permutations, product
gens = [15, 60, 240, 170]                     # hammingGens in CodesLight.lean
def span(g):
    out = set()
    for c in product((0, 1), repeat=len(g)):
        w = 0
        for b, x in zip(c, g):
            if b: w ^= x
        out.add(w)
    return out
H = span(gens)
def permute(w, p): return sum(((w >> i) & 1) << p[i] for i in range(8))
for p in permutations(range(8)):               # a relabelled Hamming code meeting H only in 0 and all-ones
    H2 = {permute(w, p) for w in H}
    if H & H2 == {0, 255}: break
def dist(code):
    d = {}
    for w in code: k = bin(w).count("1"); d[k] = d.get(k, 0) + 1
    return dict(sorted(d.items()))
plain = {a | (b << 8) | (c << 16) for a in H for b in H for c in H}
turyn = {(a ^ x) | ((b ^ x) << 8) | ((a ^ b ^ x) << 16) for a in H for b in H for x in H2}
print("Hamming:", len(H), "words", dist(H))
print("side by side (E8^3 code):", len(plain), "words", dist(plain))
print("Turyn twist:             ", len(turyn), "words", dist(turyn))
print("Golay's distribution is {0:1, 8:759, 12:2576, 16:759, 24:1}")
