# 17_curve_E197_selects_the_tower.sage  (2026-09-03)
# Re-runs the E_197 curve route of the receipt
# thesis_final/05_brandt_hamiltonian/sage/04b_curve_route_E197.sage
# (chapter text 05_brandt_hamiltonian/chapter.md lines 2175-2293). E =
# EllipticCurve('197a1'): Weierstrass equation, c4, discriminant, conductor;
# #E(F_p) for p in {2,3,5,7} and p in {167,263,349}; a_p for p in
# {3,5,11,19,29,59}; Coxeter-pair products a_7 a_23, a_11 a_19, a_13 a_17,
# and a_1 a_29 (a_1:=1); Sym^2 values a_p^2-p for the first ten primes;
# truncated Euler product prod_{p<=29} p/#E(F_p). Uniqueness scan: among
# Cremona curves of conductor < 10000 with good reduction at 2,3,5,7, count
# those matching #E(F_2)=5, #E(F_3)=4, #E(F_5)=6, #E(F_7)=11. Numbers only.
from sage.all import *

print("=" * 70)
print("E197 = EllipticCurve('197a1')")
print("=" * 70)

E = EllipticCurve('197a1')
print("Weierstrass equation:", E)
print("c4 =", E.c4())
print("discriminant =", E.discriminant())
print("conductor =", E.conductor())

print("\n#E(F_p) for p in {2,3,5,7}:")
first_target = {2: 5, 3: 4, 5: 6, 7: 11}
for p in [2, 3, 5, 7]:
    print("  #E(F_%d) = %d  (expected %d)" % (p, E.Np(p), first_target[p]))

print("\n#E(F_p) for p in {167, 263, 349}:")
level_target = {167: 156, 263: 238, 349: 370}
for p in [167, 263, 349]:
    print("  #E(F_%d) = %d  (expected %d)" % (p, E.Np(p), level_target[p]))

print("\na_p for p in {3,5,11,19,29,59}:")
for p in [3, 5, 11, 19, 29, 59]:
    print("  a_%d =" % p, E.ap(p))

print("\nCoxeter-pair products:")
pairs = [(7, 23), (11, 19), (13, 17)]
pair_products = []
for m1, m2 in pairs:
    a1, a2 = E.ap(m1), E.ap(m2)
    prod = a1 * a2
    pair_products.append(prod)
    print("  a_%d * a_%d = %d * %d = %d" % (m1, m2, a1, a2, prod))
a1_val = 1
a29 = E.ap(29)
prod_1_29 = a1_val * a29
print("  a_1 * a_29 = %d * %d = %d  (a_1 := 1)" % (a1_val, a29, prod_1_29))
print("  expected: a_7 a_23=9, a_11 a_19=-12, a_13 a_17=16, a_1 a_29=7")

print("\nSym^2 values a_p^2 - p for the first ten primes:")
sym2_vals = []
first_ten = list(prime_range(30))[:10]
for p in first_ten:
    ap = E.ap(p)
    val = ap**2 - p
    sym2_vals.append(val)
    print("  p=%2d: a_p=%3d  a_p^2-p = %d" % (p, ap, val))
print("  expected: [2, -3, -5, 2, 5, -9, 47, -10, -14, 20]")

print("\nTruncated Euler product prod_{p<=29} p/#E(F_p):")
prod_ratio = QQ(1)
for p in prime_range(30):
    Np = E.Np(p)
    prod_ratio *= QQ(p) / QQ(Np)
    print("  p=%2d: #E(F_p)=%3d, ratio so far =" % (p, Np), prod_ratio)
print("  final product =", prod_ratio, "=", prod_ratio.factor())
expected_ratio = QQ(7 * 17 * 19 * 29) / QQ(2**10 * 3**3 * 23)
print("  expected 7*17*19*29/(2^10*3^3*23) =", expected_ratio, "=", expected_ratio.factor())
print("  match:", prod_ratio == expected_ratio)

print("\n" + "=" * 70)
print("Uniqueness scan: Cremona curves, conductor < 10000,")
print("good reduction at {2,3,5,7}, matching #E(F_2..7) = (5,4,6,11)")
print("=" * 70)

try:
    C = CremonaDatabase()
    max_cond = C.largest_conductor()
    print("CremonaDatabase available, largest conductor =", max_cond)
    scan_bound = min(10000, max_cond + 1)
except Exception as ex:
    print("CremonaDatabase not fully available (%s); falling back to conductor < 1000" % ex)
    C = None
    scan_bound = 1000

matches = []
scanned = 0
if C is not None:
    for N in range(1, scan_bound):
        if gcd(N, 2 * 3 * 5 * 7) != 1:
            continue
        for cls in C.isogeny_classes(N):
            ainvs = cls[0][0]
            Ecand = EllipticCurve(ainvs)
            scanned += 1
            ok = True
            for p, target in first_target.items():
                if Ecand.Np(p) != target:
                    ok = False
                    break
            if ok:
                matches.append((N, ainvs))

print("scanned isogeny classes with good reduction at {2,3,5,7}, conductor <", scan_bound, ":", scanned)
print("matches found:", matches)
print("expected: exactly the isogeny class 197a (conductor 197, a-invariants [0,0,1,-5,4])")
