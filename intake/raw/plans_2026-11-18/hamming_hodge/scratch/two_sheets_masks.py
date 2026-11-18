"""two_sheets_masks (helper for TwoSheets.lean, 2026-11-18): the basis masks of the extended binary QR codes mod 7 and 23
(bit x for x in F_p, bit p for infinity) as two_sheets.py builds them, and a coordinate permutation carrying the QR code
mod 7 onto the cube code of CodeHodge (the supports {x : a.x odd} and their complements, x in Fin 3 -> Fin 2 indexed
little-endian as finFunctionFinEquiv does).  Usage: /usr/bin/python3 -I .../two_sheets_masks.py"""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import two_sheets as ts
for p in (7, 23):
    W = ts.qr_extended(p)
    B = ts.rank_f2(W)
    print(p, "basis", sorted(B), "words", len(W))
# cube code: index of x = x0 + 2 x1 + 4 x2
cube = set()
for a in itertools.product((0, 1), repeat=3):
    w = 0
    for idx in range(8):
        x = [(idx >> k) & 1 for k in range(3)]
        if sum(ai * xi for ai, xi in zip(a, x)) % 2 == 1:
            w |= 1 << idx
    cube.add(w); cube.add(w ^ 0xFF)
q7 = set(ts.qr_extended(7))
for perm in itertools.permutations(range(8)):
    img = {sum(1 << perm[i] for i in range(8) if (w >> i) & 1) for w in q7}
    if img == cube:
        print("perm (QR coordinate i -> cube index perm[i])", list(perm)); break
print("cube words", sorted(cube))
