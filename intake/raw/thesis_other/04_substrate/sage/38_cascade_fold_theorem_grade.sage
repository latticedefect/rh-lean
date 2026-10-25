# =============================================================================
# 38_cascade_fold_theorem_grade.sage
# Make the cascade fold count 1+2+4+8 = 15 = H(167) theorem-grade.
#
# The claim: orbit-b (12 eigenvalues) splits as 4+8 = (d=16 fold) + (d=24 fold).
# Test: does Q_b(T) (degree 12) factor over Q(sqrt(5)) into (deg 4)(deg 8)?
# Test: does the Hecke algebra at T_3 or T_7 naturally split the 12 into 4+8?
# Test: does the Galois group of Q_b decompose as a wreath product reflecting 2^2 + 2^3?
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

print("=" * 72)
print(" CASCADE FOLD THEOREM-GRADE: DOES ORBIT-B SPLIT 4+8 ALGEBRAICALLY?")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 THE ORBIT-B POLYNOMIAL
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 THE ORBIT-B POLYNOMIAL Q_b(T)")
print("-" * 60)

B = BrandtModule(167).hecke_matrix(2)
cp = B.charpoly()
T = cp.parent().gen()

# Factor the charpoly
golden = T**2 + T - 1
eisenstein = T - 3

# Remove Eisenstein and orbit-a
Qb = cp // (eisenstein * golden)
print("  charpoly = (T-3)(T^2+T-1) * Q_b(T)")
print("  Q_b(T) = %s" % Qb)
print("  degree(Q_b) = %d" % Qb.degree())

# ═══════════════════════════════════════════════════════════════════════
# §2 DOES Q_b FACTOR OVER Q(sqrt(5))?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 FACTORING Q_b OVER Q(sqrt(5))")
print("-" * 60)

# The golden field
K5 = NumberField(T**2 - 5, 'a')
a = K5.gen()  # a = sqrt(5)
phi_K = (1 + a) / 2  # phi in K5

R5 = PolynomialRing(K5, 'x')
x = R5.gen()

Qb_K5 = R5([QQ(c) for c in Qb.list()])
factors_K5 = Qb_K5.factor()

print("  Q_b over Q(sqrt(5)) factors as:")
for f, m in factors_K5:
    print("    degree %d (multiplicity %d): %s" % (f.degree(), m, f))

degrees = sorted([f.degree() for f, m in factors_K5])
print("\n  Factor degrees: %s" % degrees)
print("  Sum: %d" % sum(degrees))

if 4 in degrees and 8 in degrees:
    print("  SPLITS 4+8 over Q(sqrt(5))? YES")
elif sorted(degrees) == [4, 8]:
    print("  SPLITS 4+8 over Q(sqrt(5))? YES (exact)")
else:
    print("  SPLITS 4+8 over Q(sqrt(5))? NO — degrees are %s" % degrees)

# ═══════════════════════════════════════════════════════════════════════
# §3 DOES Q_b FACTOR OVER Q?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 FACTORING Q_b OVER Q")
print("-" * 60)

factors_Q = Qb.factor()
print("  Q_b over Q factors as:")
for f, m in factors_Q:
    print("    degree %d (multiplicity %d)" % (f.degree(), m))

degrees_Q = sorted([f.degree() for f, m in factors_Q])
print("\n  Factor degrees over Q: %s" % degrees_Q)

# ═══════════════════════════════════════════════════════════════════════
# §4 THE HECKE OPERATOR T_3 ON THE ORBIT-B SPACE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 T_3 (STRONG FORCE) ACTION ON ORBIT-B")
print("-" * 60)

B3 = BrandtModule(167).hecke_matrix(3)
eigs_B2 = sorted([float(e) for e in B.eigenvalues()], reverse=True)
eigs_B3 = sorted([float(e) for e in B3.eigenvalues()], reverse=True)

print("  B₂(167) eigenvalues: %s" % [round(e, 4) for e in eigs_B2])
print("  B₃(167) eigenvalues: %s" % [round(e, 4) for e in eigs_B3])

# The orbit-b eigenvalues of B2
phi_val = float((1 + sqrt(5)) / 2)
inv_phi = float(1 / phi_val)
orbitb_B2 = []
for e in eigs_B2:
    if abs(e - 3.0) > 0.01 and abs(e - inv_phi) > 0.05 and abs(e + phi_val) > 0.05:
        orbitb_B2.append(e)

print("\n  Orbit-b eigenvalues of B₂:")
for i, e in enumerate(orbitb_B2):
    print("    %d: %+.6f" % (i, e))

# ═══════════════════════════════════════════════════════════════════════
# §5 THE SIMULTANEOUS EIGENVALUE PAIRS (B2, B3)
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 SIMULTANEOUS EIGENVECTORS: (B₂, B₃) EIGENVALUE PAIRS")
print("-" * 60)

# Since [B2, B3] = 0 (Hecke operators commute), they share eigenvectors
# Compute the simultaneous eigenvalues

# Diagonalize B2
B2_evals_vecs = B.eigenvectors_right()

print("  %-4s  %-12s  %-12s  %-8s" % ("#", "lambda_2", "lambda_3", "sector"))
print("  " + "-" * 40)

# For each B2 eigenvector, compute B3 eigenvalue
idx = 0
orbitb_pairs = []
for eval2, vecs, mult in B2_evals_vecs:
    for v in vecs:
        # v is a B2 eigenvector. Compute B3*v and check if it's proportional
        B3v = B3 * v
        # The B3 eigenvalue is (B3*v)[j] / v[j] for any nonzero v[j]
        for j in range(len(v)):
            if abs(v[j]) > 1e-10:
                eval3 = float(B3v[j] / v[j])
                break

        e2 = float(eval2)
        sector = "Eisenstein" if abs(e2 - 3.0) < 0.01 else \
                 "orbit-a" if abs(e2 - inv_phi) < 0.05 or abs(e2 + phi_val) < 0.05 else \
                 "orbit-b"

        print("  %-4d  %+12.6f  %+12.6f  %-8s" % (idx, e2, eval3, sector))

        if sector == "orbit-b":
            orbitb_pairs.append((e2, eval3))
        idx += 1

# ═══════════════════════════════════════════════════════════════════════
# §6 DOES T_3 SPLIT THE 12 ORBIT-B INTO 4+8?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 DOES T_3 SPLIT ORBIT-B INTO TWO GROUPS?")
print("-" * 60)

# Sort orbit-b pairs by B3 eigenvalue
orbitb_pairs.sort(key=lambda p: p[1], reverse=True)
print("  Orbit-b sorted by B₃ eigenvalue:")
for i, (e2, e3) in enumerate(orbitb_pairs):
    print("    %2d: (B2=%+8.4f, B3=%+8.4f)" % (i, e2, e3))

# Check for a natural gap in the B3 eigenvalues
b3_vals = [p[1] for p in orbitb_pairs]
gaps = [(b3_vals[i] - b3_vals[i+1], i) for i in range(len(b3_vals)-1)]
gaps.sort(reverse=True)

print("\n  Largest gaps in B₃ eigenvalues:")
for gap, pos in gaps[:5]:
    print("    gap = %.4f between positions %d and %d" % (gap, pos, pos+1))

biggest_gap_pos = gaps[0][1]
group1 = orbitb_pairs[:biggest_gap_pos+1]
group2 = orbitb_pairs[biggest_gap_pos+1:]

print("\n  Split at largest gap (position %d):" % biggest_gap_pos)
print("    Group 1: %d eigenvalues (B3 > %.4f)" % (len(group1), b3_vals[biggest_gap_pos]))
print("    Group 2: %d eigenvalues (B3 < %.4f)" % (len(group2), b3_vals[biggest_gap_pos+1]))

if len(group1) == 4 and len(group2) == 8:
    print("    SPLITS 4+8! ✓")
elif len(group1) == 8 and len(group2) == 4:
    print("    SPLITS 8+4! ✓")
else:
    print("    Split is %d+%d (not 4+8)" % (len(group1), len(group2)))

# ═══════════════════════════════════════════════════════════════════════
# §7 THE GALOIS GROUP OF Q_b
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§7 THE GALOIS GROUP OF Q_b")
print("-" * 60)

# Q_b is degree 12. Its Galois group determines the algebraic structure.
# If it's S_12 (generic), there's no algebraic 4+8 split.
# If it has a block system of sizes 4+8, the split is Galois-theoretic.

try:
    K_b = NumberField(Qb, 'b')
    G = K_b.galois_group()
    print("  Galois group of Q_b: %s" % G)
    print("  Order: %d" % G.order())
except Exception as e:
    print("  Galois group computation: %s" % str(e)[:80])
    print("  (degree 12 Galois group computation may be expensive)")
    print("  Trying discriminant instead...")
    disc = Qb.discriminant()
    print("  disc(Q_b) = %d" % disc)
    print("  |disc| factored: %s" % factor(abs(disc)))

# ═══════════════════════════════════════════════════════════════════════
# §8 CHECK: DOES THE ATKIN-LEHNER W SPLIT THE 12?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§8 ATKIN-LEHNER W ON ORBIT-B")
print("-" * 60)

# All orbit-b modes have W = +1 (from §12.1.3b)
# So W does NOT split the 12.
print("  All 12 orbit-b eigenvalues have W = +1 (time-symmetric)")
print("  The Atkin-Lehner involution does NOT split orbit-b")
print("  (It splits 15 = 13(W=+1) + 2(W=-1), with orbit-a = W=-1)")

# ═══════════════════════════════════════════════════════════════════════
# §9 CHECK: DOES THE SIGN OF B₂ EIGENVALUE SPLIT THE 12?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§9 EIGENVALUE SIGN (KREIN) ON ORBIT-B")
print("-" * 60)

pos_orbitb = [e for e in orbitb_B2 if e > 0]
neg_orbitb = [e for e in orbitb_B2 if e < 0]

print("  Positive orbit-b eigenvalues: %d" % len(pos_orbitb))
print("  Negative orbit-b eigenvalues: %d" % len(neg_orbitb))
print("  Split: %d + %d" % (len(pos_orbitb), len(neg_orbitb)))

if len(pos_orbitb) == 6 and len(neg_orbitb) == 6:
    print("  Krein sign splits orbit-b as 6+6 (not 4+8)")
elif len(pos_orbitb) == 4 and len(neg_orbitb) == 8:
    print("  Krein sign splits orbit-b as 4+8! ✓")
else:
    print("  Split is %d+%d" % (len(pos_orbitb), len(neg_orbitb)))

print("\n" + "=" * 72)
print(" SUMMARY")
print("=" * 72)
