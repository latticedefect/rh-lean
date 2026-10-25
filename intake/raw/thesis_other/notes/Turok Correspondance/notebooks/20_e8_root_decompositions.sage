# 20_e8_root_decompositions.sage  (2026-09-03)
# Re-runs the C_3 colour-action decomposition of the 240 E_8 roots, standing
# on the receipts:
#   thesis_final/experiments/sage/ch08_gauge/03_so10_root_sectors_brandt_correspondence.sage
#     (the C_3 = cyclic permutation of coordinates (0,1,2) action; the 72/168
#      split; the SO(10) 72=40+16+16 split; the three-colour-reference
#      orthogonality classification 40/96/66/38; the Brandt-sector
#      correspondence 240 = 1x40 + 2x16 + 12x14)
#   thesis_final/experiments/sage/ch08_gauge/01_seventytwo_not_a_duality.sage
#     (same C_3 convention, cross-check of the 72/168 split)
#   thesis_final/experiments/sage/ch08_gauge/03_colored_e8_roots.sage
#     (the E_6-reading 240 = 72+6+162 split — a formula-level identity check,
#      not a per-root coordinate classification; reproduced as such below)
#   thesis_final/04_substrate/sage/19_e8_partition_direct.sage
#     (56-regular adjacency at inner product +1)
# and chapter text 08_gauge_group_fcc/chapter.md lines 799-933, 1110-1120.
# Root coordinates: RootSystem(['E',8]).ambient_space().roots() (standard
# +-e_i+-e_j / half-integer basis). C_3 action = cyclic permutation of
# coordinates 0,1,2 (fixing 3-7), per the two receipts named above. Numbers
# only.
from sage.all import *
from collections import Counter

print("=" * 70)
print("E_8 ROOTS: RootSystem(['E',8]).ambient_space().roots()")
print("=" * 70)

E8amb = RootSystem(['E', 8]).ambient_space()
roots_amb = list(E8amb.roots())
print("total roots:", len(roots_amb))
assert len(roots_amb) == 240

# Coordinate tuples (rational), 8-vectors
roots = [tuple(QQ(c) for c in r.to_vector()) for r in roots_amb]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


norms = set(dot(r, r) for r in roots)
print("norms:", norms)

# ─── C_3 = cyclic permutation of coordinates 0,1,2 ─────────────────────
print("\n" + "=" * 70)
print("C_3 ACTION = cyclic permutation of coordinates (0,1,2)")
print("=" * 70)


def c3(v):
    return (v[2], v[0], v[1]) + tuple(v[3:])


rootset = set(roots)
preserved = all(c3(r) in rootset for r in roots)
print("C_3 preserves the root system:", preserved)

neutral = [r for r in roots if c3(r) == r]
colored = [r for r in roots if c3(r) != r]
print("fixed (neutral) =", len(neutral), " moved (colored) =", len(colored))
print("expected: 72 fixed, 168 moved")

# ─── neutral 72 = 40 (D5 adjoint, coords 3-7 only) + 16 (S+) + 16 (S-) ──
print("\n" + "=" * 70)
print("SPLIT OF THE FIXED 72: integer roots in coords 3-7, half-integer split by parity")
print("=" * 70)

d5_adjoint = [r for r in neutral if all(x == 0 for x in r[:3])]
halfint_neutral = [r for r in neutral if r not in set(d5_adjoint)]
Splus = [r for r in halfint_neutral if r[0] > 0]
Sminus = [r for r in halfint_neutral if r[0] < 0]


def minus_in_internal(r):
    return sum(1 for x in r[3:] if x < 0)


print("D5 adjoint (integer roots, coords 3-7 only):", len(d5_adjoint))
print("half-integer neutral:", len(halfint_neutral), "-> S+ (x0=x1=x2=+1/2):", len(Splus),
      " S- (x0=x1=x2=-1/2):", len(Sminus))
print("S+ all even minus-count in coords 3-7:", all(minus_in_internal(r) % 2 == 0 for r in Splus))
print("S- all odd minus-count in coords 3-7:", all(minus_in_internal(r) % 2 == 1 for r in Sminus))
print("expected: 40, 16, 16")

# ─── four-way orthogonality classification ─────────────────────────────
print("\n" + "=" * 70)
print("FOUR-WAY CLASSIFICATION: orthogonal to how many of {[110],[101],[011]}")
print("=" * 70)

colorrefs = [(1, 1, 0, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0, 0, 0), (0, 1, 1, 0, 0, 0, 0, 0)]


def perp_count(r):
    return sum(1 for c in colorrefs if dot(r, c) == 0)


cat = Counter(perp_count(r) for r in roots)
print("perp to 3 (all):", cat[3])
print("perp to 2:", cat[2])
print("perp to 1:", cat[1])
print("perp to 0 (none):", cat[0])
print("sum:", cat[3] + cat[2] + cat[1] + cat[0])
print("expected: 40, 96, 66, 38")

# ─── fourth moment sum_beta (alpha.beta)^4 for every root alpha ────────
print("\n" + "=" * 70)
print("FOURTH MOMENT: sum_beta (alpha.beta)^4 over all 240 beta, for every alpha")
print("=" * 70)

fourth_moments = []
for a in roots:
    s = sum(dot(a, b) ** 4 for b in roots)
    fourth_moments.append(s)
fm_set = set(fourth_moments)
print("distinct values of sum_beta (alpha.beta)^4 over all 240 alpha:", fm_set)
print("expected: {144} for all 240 roots")

# ─── neighbour count at inner product +1 ───────────────────────────────
print("\n" + "=" * 70)
print("NEIGHBOUR COUNT at inner product +1")
print("=" * 70)

adj_counts = []
for i, a in enumerate(roots):
    c = sum(1 for j, b in enumerate(roots) if j != i and dot(a, b) == 1)
    adj_counts.append(c)
print("distinct neighbour counts (inner product = 1):", set(adj_counts))
print("expected: {56} (56-regular)")

# ─── E8 subset E6 x SU(3): 72 + 6 + 162, as the receipt defines it ─────
print("\n" + "=" * 70)
print("E_8 >= E_6 x SU(3): 240 = 72 + 6 + 162")
print("(receipt 03_colored_e8_roots.sage: formula-level identity check, NOT an")
print(" independent per-root coordinate classification of 6 vs 162 -- reproduced as such)")
print("=" * 70)

print("72 = colorless (same C_3-fixed 72 set found above) = 8*9 =", 8 * 9, " = 12*6 =", 12 * 6)
print("6  = pure-color (SU(3)_C root count) = floor(3*4/2) =", 3 * 4 // 2)
print("162 = mixed-color (bifundamental) = 2*81 =", 2 * 81, " = 2*3^4 =", 2 * 3**4)
print("72 + 6 + 162 =", 72 + 6 + 162, " (expected 240)")
print("consistency with the colored=168 found above: 6 + 162 =", 6 + 162, " (expected 168)")
print("NOTE: the receipt does not itself construct the 6/162 split from root")
print("coordinates (unlike the SO(10) 168 = 12+60+96 split, which is a coordinate")
print("classification, verified separately below); only the arithmetic identity")
print("72+6+162=240 and 6+162=168 is checked here.")

# ─── SO(10) coordinate classification of the colored 168 (companion check) ──
print("\n" + "=" * 70)
print("companion: SO(10) coordinate split of the colored 168 = 12 (B3) + 60 (mixed) + 96 (colored spinor)")
print("=" * 70)

b3_fcc = [r for r in colored if all(x == 0 for x in r[3:])]
mixed = [r for r in colored if any(x != 0 for x in r[:3]) and any(x != 0 for x in r[3:])
         and all(x == int(x) for x in r)]
colored_spinor = [r for r in colored if any(x != int(x) for x in r)]
print("B3 FCC (nonzero only coords 0-2, integer):", len(b3_fcc))
print("mixed (one spatial + one internal, integer):", len(mixed))
print("colored spinor (half-integer):", len(colored_spinor))
print("sum:", len(b3_fcc) + len(mixed) + len(colored_spinor), " (expected 12, 60, 96, total 168)")

# ─── Brandt-sector correspondence 240 = 1x40 + 2x16 + 12x14 ────────────
print("\n" + "=" * 70)
print("BRANDT-SECTOR CORRESPONDENCE: 240 = 1x40 (Eisenstein->D5 adjoint)")
print("                                  + 2x16 (orbit-a->S+ (+) S-)")
print("                                  + 12x14 (orbit-b->G2 fund)")
print("=" * 70)
term1 = 1 * len(d5_adjoint)
term2 = 2 * len(Splus)
term3 = 12 * (len(colored) // 12)
print("1x40 =", term1, " 2x16 =", term2, " 12x(168/12) = 12x%d =" % (len(colored) // 12), term3)
print("total =", term1 + term2 + term3, " (expected 240)")
print("168 / 12 =", len(colored) / 12, " (expected 14 = dim G2)")

print("\n" + "=" * 70)
print("VERDICTS")
print("=" * 70)
checks = [
    ("neutral fixed by C3", len(neutral), 72),
    ("colored moved by C3", len(colored), 168),
    ("D5 adjoint (integer, coords 3-7)", len(d5_adjoint), 40),
    ("S+ (half-integer, even minus)", len(Splus), 16),
    ("S- (half-integer, odd minus)", len(Sminus), 16),
    ("perp to 3 color refs", cat[3], 40),
    ("perp to 2 color refs", cat[2], 96),
    ("perp to 1 color ref", cat[1], 66),
    ("perp to 0 color refs", cat[0], 38),
    ("fourth moment (single value)", list(fm_set)[0] if len(fm_set) == 1 else fm_set, 144),
    ("neighbour count (single value)", list(set(adj_counts))[0] if len(set(adj_counts)) == 1 else set(adj_counts), 56),
    ("B3 FCC", len(b3_fcc), 12),
    ("mixed", len(mixed), 60),
    ("colored spinor", len(colored_spinor), 96),
]
for label, got, exp in checks:
    status = "matches the chapter" if got == exp else "differs: got %s expected %s" % (got, exp)
    print("  %-35s %s" % (label, status))
