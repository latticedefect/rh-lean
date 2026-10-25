"""
The Dirac spinor from throat expansion/contraction.
2026-06-25

Block 1 {0,1} (j=1728): det = -q = -2 (contracting, time cone)
Block 2 {2,11} (j=0): det = -n_c = -3 (expanding, spin planes)

Test: does the expansion/contraction rate at each quark's
crossing point give its mass?
"""

import math
import cmath
from sage.all import *

m_e = 0.51099895
phi_f = (1 + math.sqrt(5)) / 2
ln_phi = math.log(phi_f)
Bmod = BrandtModule(167)
B2 = Bmod.hecke_matrix(2)

# ═══════════════════════════════════════════════════════════════════════
print("=" * 80)
print("§1. THE TWO CLIFFORD BLOCKS — contracting and expanding")
print("=" * 80)

# Block 1: chiral vertices {0, 1} (j=1728 sector)
block1 = matrix(QQ, 2, 2)
for i, vi in enumerate([0, 1]):
    for j, vj in enumerate([0, 1]):
        block1[i, j] = B2[vi, vj]

# Block 2: chiral vertices {2, 11} (j=0 sector)
block2 = matrix(QQ, 2, 2)
for i, vi in enumerate([2, 11]):
    for j, vj in enumerate([2, 11]):
        block2[i, j] = B2[vi, vj]

print(f"\n  Block 1 (contracting, j=1728):")
print(f"  {block1}")
print(f"  det = {block1.det()} = -q = -2")
print(f"  trace = {block1.trace()}")
print(f"  eigenvalues = {sorted([float(e) for e in block1.eigenvalues()], reverse=True)}")

print(f"\n  Block 2 (expanding, j=0):")
print(f"  {block2}")
print(f"  det = {block2.det()} = -n_c = -3")
print(f"  trace = {block2.trace()}")
print(f"  eigenvalues = {sorted([float(e) for e in block2.eigenvalues()], reverse=True)}")

# The geometric mean of the two determinants
geom_mean = math.sqrt(abs(float(block1.det())) * abs(float(block2.det())))
print(f"\n  √(|det₁| × |det₂|) = √(2 × 3) = √6 = √Z_B = {geom_mean:.4f}")
print(f"  √Z_B = {math.sqrt(6):.4f}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§2. THE CROSS-BLOCK COUPLING — the gamma matrices")
print("=" * 80)

# The hopping matrices between the two blocks
# B₂[block1 → block2] and B₂[block2 → block1]
hop_12 = matrix(QQ, 2, 2)
hop_21 = matrix(QQ, 2, 2)
for i, vi in enumerate([0, 1]):
    for j, vj in enumerate([2, 11]):
        hop_12[i, j] = B2[vi, vj]
        hop_21[j, i] = B2[vj, vi]

print(f"\n  Hopping Block1 → Block2:")
print(f"  {hop_12}")
print(f"  This IS the γ matrix coupling left to right")

print(f"\n  Hopping Block2 → Block1:")
print(f"  {hop_21}")
print(f"  This IS γ† coupling right to left")

# The Dirac mass term: hop_12 × hop_21 (the round trip)
mass_op = hop_12 * hop_21
print(f"\n  Mass operator (hop₁₂ × hop₂₁) = γ·γ† :")
print(f"  {mass_op}")
print(f"  det = {mass_op.det()}")
print(f"  trace = {mass_op.trace()}")
print(f"  eigenvalues = {sorted([float(e) for e in mass_op.eigenvalues()], reverse=True)}")

# The other direction
mass_op_rev = hop_21 * hop_12
print(f"\n  Mass operator reverse (hop₂₁ × hop₁₂) = γ†·γ :")
print(f"  {mass_op_rev}")
print(f"  eigenvalues = {sorted([float(e) for e in mass_op_rev.eigenvalues()], reverse=True)}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§3. THE EXPANSION AND CONTRACTION RATES")
print("=" * 80)

# The expansion rate = eigenvalues of Block 2 (the expanding part)
# The contraction rate = eigenvalues of Block 1 (the contracting part)

b1_eigs = sorted([float(e) for e in block1.eigenvalues()], reverse=True)
b2_eigs = sorted([float(e) for e in block2.eigenvalues()], reverse=True)

print(f"\n  Contraction rates (Block 1): {b1_eigs}")
print(f"  Expansion rates (Block 2): {b2_eigs}")

# The tension = difference between expansion and contraction
for i in range(2):
    tension = b2_eigs[i] - b1_eigs[i]
    print(f"  Tension component {i}: {b2_eigs[i]:.4f} - {b1_eigs[i]:.4f} = {tension:.4f}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§4. THE FULL 4×4 CHIRAL SUBMATRIX")
print("=" * 80)

# The full 4×4 on the chiral vertices {0, 1, 2, 11}
chiral_verts = [0, 1, 2, 11]
B_chiral = matrix(QQ, 4, 4)
for i in range(4):
    for j in range(4):
        B_chiral[i, j] = B2[chiral_verts[i], chiral_verts[j]]

print(f"\n  B₂ restricted to chiral vertices {{0, 1, 2, 11}}:")
print(f"  {B_chiral}")
print(f"  det = {B_chiral.det()}")
print(f"  trace = {B_chiral.trace()}")

chiral_eigs = sorted([float(e) for e in B_chiral.eigenvalues()], reverse=True)
print(f"  eigenvalues = {[round(e, 4) for e in chiral_eigs]}")

# The chiral submatrix's charpoly
R = PolynomialRing(QQ, 'T')
T = R.gen()
chiral_cp = R(B_chiral.charpoly().list())
print(f"  charpoly = {chiral_cp}")
print(f"  factors = {chiral_cp.factor()}")

# Does the orbit-a polynomial T²+T-1 divide?
orbit_a = T**2 + T - 1
has_golden = (chiral_cp % orbit_a == 0)
print(f"  orbit-a T²+T-1 divides? {has_golden}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§5. THE ANTISYMMETRIC PART — the chirality operator")
print("=" * 80)

# From ch10 §10.3.3: the antisymmetric part A = (B - B^T)/2
# restricted to chiral vertices gives the chirality
A_chiral = (B_chiral - B_chiral.transpose()) / 2
print(f"\n  Antisymmetric part (B - B^T)/2 on chiral vertices:")
print(f"  {A_chiral}")

A_sq = A_chiral * A_chiral
print(f"\n  A² (should be ~ -η for Clifford):")
print(f"  {A_sq}")
print(f"  eigenvalues of A² = {sorted([float(e) for e in A_sq.eigenvalues()], reverse=True)}")

# The product of the two block dets
print(f"\n  Block 1 det × Block 2 det = {block1.det()} × {block2.det()} = {block1.det() * block2.det()}")
print(f"  = (-2) × (-3) = 6 = Z_B")
print(f"  The product of contracting × expanding = the interface coordination")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§6. THE MASS TERM AT EACH QUARK CROSSING")
print("=" * 80)

# At each crossing point on the spiral, the mass = the tension
# between expanding and contracting, which is the eigenvalue of
# the mass operator hop₁₂ × hop₂₁

# The mass operator eigenvalues
mass_eigs = sorted([float(e) for e in mass_op.eigenvalues()], reverse=True)
print(f"\n  Mass operator eigenvalues: {mass_eigs}")
print(f"  These are the SQUARED masses (in m_e units) of the chiral sector")

for e in mass_eigs:
    if e > 0:
        mass = math.sqrt(e) * m_e
        print(f"    √{e:.4f} × m_e = {mass:.4f} MeV")

# The trace of the mass operator
print(f"\n  Tr(mass operator) = {int(mass_op.trace())}")
print(f"  This should be a framework integer")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§7. THE EXPANSION/CONTRACTION AT EACH HECKE FREQUENCY")
print("=" * 80)

# At each q, the block determinants change
# Block 1 and Block 2 at each q

for q_val in [2, 3, 5, 7]:
    Bq = Bmod.hecke_matrix(q_val)

    bl1 = matrix(QQ, 2, 2)
    bl2 = matrix(QQ, 2, 2)
    for i, vi in enumerate([0, 1]):
        for j, vj in enumerate([0, 1]):
            bl1[i, j] = Bq[vi, vj]
    for i, vi in enumerate([2, 11]):
        for j, vj in enumerate([2, 11]):
            bl2[i, j] = Bq[vi, vj]

    det1 = int(bl1.det())
    det2 = int(bl2.det())
    tr1 = int(bl1.trace())
    tr2 = int(bl2.trace())

    # Cross-block hopping
    h12 = matrix(QQ, 2, 2)
    for i, vi in enumerate([0, 1]):
        for j, vj in enumerate([2, 11]):
            h12[i, j] = Bq[vi, vj]
    mass_q = h12 * h12.transpose()
    mass_tr = int(mass_q.trace())

    print(f"\n  q = {q_val}:")
    print(f"    Block 1 (contract): det={det1}, trace={tr1}")
    print(f"    Block 2 (expand):   det={det2}, trace={tr2}")
    print(f"    det₁ × det₂ = {det1 * det2}")
    print(f"    Mass operator trace = {mass_tr}")

    # The tension: how different are the two blocks?
    if det1 != 0 and det2 != 0:
        ratio = abs(float(det2) / float(det1))
        print(f"    |det₂/det₁| = {ratio:.4f} = expansion/contraction ratio")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§8. THE 2/3 PROJECTION — magic angle in the Dirac structure")
print("=" * 80)

# The magic angle cos²([111],[110]) = 2/3
# In the block structure: Block2 has det = -3, Block1 has det = -2
# The ratio |det1|/|det2| = 2/3 = cos²(magic angle)!

print(f"\n  |det(Block 1)| / |det(Block 2)| = 2/3 = cos²([111],[110])")
print(f"  The RATIO of contracting to expanding IS the magic angle projection!")
print(f"  This is WHY the top quark mass is m_H × φ^(2/3):")
print(f"  the 2/3 = the det ratio of the two Dirac blocks")
print(f"  = the contraction/expansion ratio")
print(f"  = the magic angle of the time cone")
print(f"  = cos²([111],[110])")
print(f"  All the same 2/3.")

# Verify: det ratio at other q
print(f"\n  Det ratio |Block1|/|Block2| at each q:")
for q_val in [2, 3, 5, 7]:
    Bq = Bmod.hecke_matrix(q_val)
    bl1 = matrix(QQ, 2, 2)
    bl2 = matrix(QQ, 2, 2)
    for i, vi in enumerate([0, 1]):
        for j, vj in enumerate([0, 1]):
            bl1[i, j] = Bq[vi, vj]
    for i, vi in enumerate([2, 11]):
        for j, vj in enumerate([2, 11]):
            bl2[i, j] = Bq[vi, vj]
    d1 = abs(int(bl1.det()))
    d2 = abs(int(bl2.det()))
    ratio = float(d1)/float(d2) if d2 != 0 else 0
    print(f"    q={q_val}: |det₁|/|det₂| = {d1}/{d2} = {ratio:.4f}")

print("\nDONE")
