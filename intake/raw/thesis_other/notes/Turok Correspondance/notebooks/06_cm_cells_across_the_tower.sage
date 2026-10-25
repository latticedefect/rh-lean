# 06_cm_cells_across_the_tower.sage  (2026-09-03)
# Extends 03_cm_cosmologies_at_167.sage across the framework tower.  For each
# prime p in the cascade {23, 67, 107, 167} and the particle levels {197, 263,
# 349}: p mod 12; whether j = 0 (their x = 3 universe) and j = 1728 (their flat
# universe, x = 0) are supersingular at p (Deuring: j = 0 iff p = 2 mod 3,
# j = 1728 iff p = 3 mod 4); the Brandt-module vertex index and |Aut| of each
# CM cell when present (|Aut|/2 read off B_ij / B_ji as in 03); H(p) = dim;
# and the Kronecker symbols (D/p) for the class-number-one discriminants.
# Numbers only.
from sage.all import *

cm = {-3: 0, -4: 1728, -7: -3375, -8: 8000, -11: -32768, -12: 54000, -16: 287496,
      -19: -884736, -27: -12288000, -28: 16581375, -43: -884736000,
      -67: -147197952000, -163: -262537412640768000}
levels = [23, 67, 107, 167, 197, 263, 349]
print("p | p mod 12 | H(p) | j=0 ss? | j=1728 ss? | vertex(j=0), |Aut| | vertex(j=1728), |Aut| | #CM(h=1) ss at p")
for p in levels:
    B = BrandtModule(p); T = B.hecke_matrix(2); n = T.nrows()
    # |Aut|/2 from the mass-weight symmetry B_ij w_j = B_ji w_i, normalised so generic = 1
    w = [None]*n; w[0] = QQ(1)
    changed = True
    while changed:
        changed = False
        for i in range(n):
            if w[i] is None: continue
            for j in range(n):
                if w[j] is None and T[i, j] != 0 and T[j, i] != 0:
                    w[j] = w[i] * T[j, i] / T[i, j]; changed = True
    m = min(x for x in w if x is not None)
    w = [x / m for x in w]                      # generic cells -> 1, j=1728 -> 2, j=0 -> 3
    F2 = GF(p**2, 'a')
    ss0 = EllipticCurve_from_j(F2(0)).is_supersingular()
    ss1728 = EllipticCurve_from_j(F2(1728)).is_supersingular()
    v0 = [i for i in range(n) if w[i] == 3]
    v1728 = [i for i in range(n) if w[i] == 2]
    nss = sum(1 for D, j in cm.items() if EllipticCurve_from_j(F2(j)).is_supersingular())
    print("%4d | %2d | %3d | %5s | %5s | %s | %s | %d/13" % (
        p, p % 12, n, ss0, ss1728,
        (str(v0) + ", |Aut| = 6") if v0 else "absent",
        (str(v1728) + ", |Aut| = 4") if v1728 else "absent", nss))
print()
print("Kronecker (D/p) for the 13 class-number-one D (−1 = inert = CM curve reduces supersingular):")
print("   D:", list(cm.keys()))
for p in levels:
    print("%4d:" % p, [kronecker(D, p) for D in cm.keys()])
print()
print("sum over the tower of #(h=1 CM curves supersingular at p):",
      sum(sum(1 for D, j in cm.items() if EllipticCurve_from_j(GF(p**2,'a')(j)).is_supersingular()) for p in levels))

# ---- search: primes at which many class-number-one CM curves are supersingular ----
# (D/p) = -1 for the six small class-number-one fields D in {-3,-4,-7,-8,-11,-19}
# (the non-fundamental -12,-16,-27,-28 give the same fields); the three Heegner
# giants -43,-67,-163 separately.  Counts by p, first primes attaining each count.
fund_small = [-3, -4, -7, -8, -11, -19]
giants = [-43, -67, -163]
def n_inert(p, Ds):
    return sum(1 for D in Ds if kronecker(D, p) == -1)
first_by_count = {}
rows = []
for p in prime_range(3, 20000):
    a = n_inert(p, fund_small); b = n_inert(p, giants)
    rows.append((p, a, b))
    key = (a, b)
    if key not in first_by_count:
        first_by_count[key] = p
print()
print("primes < 20000 inert in all six small class-number-one fields {-3,-4,-7,-8,-11,-19}:")
six = [p for p, a, b in rows if a == 6]
print("  count:", len(six), " first twenty:", six[:20])
print("  of these, inert also in k of the three Heegner-giant fields:")
for k in range(4):
    lst = [p for p, a, b in rows if a == 6 and b == k]
    print("   k = %d: count %d, first: %s" % (k, len(lst), lst[:8]))
print("  167 in the all-six list:", 167 in six, "; position:", six.index(167) + 1 if 167 in six else None)
print("  tower levels and their (small, giant) inert counts:",
      [(p, n_inert(p, fund_small), n_inert(p, giants)) for p in levels])
print("  first prime with (6, 3) [all thirteen h=1 CM curves supersingular]:", first_by_count.get((6, 3)))
print("  expected density of the all-six condition: 1/2^6 =", 1/2**6,
      "; observed:", RealField(30)(len(six)) / len(rows))
