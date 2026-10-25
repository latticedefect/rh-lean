"""
Derive quark backbones from the inter-plane structure.
2026-06-25

The quark backbones {50/13, 9, 184, 2495, 8180, 337711} are currently
IDENTIFIED combinations of walk counts. Can they be DERIVED from:
  - M₁ eigenvalues {11, -4, -6} at each q
  - Block determinants {-q, -n_c} at each q
  - Transition operator Δ = B₃ - B₂
  - The Hecke Laplacian eigenvalues at each q

The target: show that the backbone for each quark IS a specific
algebraic combination of the inter-plane invariants.
"""

import math
from sage.all import *

Bmod = BrandtModule(167)
B2 = Bmod.hecke_matrix(2)
B3 = Bmod.hecke_matrix(3)
m_e = 0.51099895
phi_f = (1 + math.sqrt(5)) / 2

# Framework constants
sigma1 = 4; sigma2 = 50; sigma3 = 34
n_c = 3; b = 7; beta0 = 11; Z_A = 12; Z_B = 6; S = 5
H167 = 15; rank_E8 = 8; N_plus = 13; dim_G2 = 14

# The 12-core and Miller planes
core = [1,2,3,4,5,6,7,8,9,10,13,14]
planeR = [1,4,7,10]
planeG = [2,3,5,13]
planeB = [6,8,9,14]

# PDG quark masses (MS-bar, MeV)
pdg = {'u': 2.16, 'd': 4.67, 's': 93.4, 'c': 1275, 'b': 4180, 't': 172570}

# The identified backbones (from FULL_PARTICLE_DERIVATION.txt)
backbones = {
    'u': QQ(50)/QQ(13),   # sigma2/N_plus
    'd': 9,                # n_c^2
    's': 184,              # rank * H(263) = 8 * 23
    'c': 2495,             # sigma2^2 - S = 2500 - 5
    'b': 8180,             # ?
    't': 337711            # ?
}

print("=" * 80)
print("§1. THE INTER-PLANE INVARIANTS AT EACH q")
print("=" * 80)

# M₁ eigenvalues at each q (from the coarsened inter-plane matrix)
for q_val in [2, 3, 5, 7]:
    Bq = Bmod.hecke_matrix(q_val)

    # Coarsened matrix: sum B[i,j] for i in plane_a, j in plane_b
    M1 = matrix(QQ, 3, 3)
    planes = [planeR, planeG, planeB]
    for a in range(3):
        for c in range(3):
            total = sum(Bq[i,j] for i in planes[a] for j in planes[c])
            M1[a,c] = total

    eigs = sorted([e for e in M1.eigenvalues()], reverse=True)
    det_M1 = M1.det()
    tr_M1 = M1.trace()

    print(f"\n  q = {q_val}:")
    print(f"    M₁ = {M1.list()}")
    print(f"    eigenvalues = {eigs}")
    print(f"    det = {det_M1}")
    print(f"    trace = {tr_M1}")

print("\n" + "=" * 80)
print("§2. CAN BACKBONE = f(M₁ eigenvalues, block dets)?")
print("=" * 80)

# At q=2: M₁ eigs = {11, -4, -6}
e1, e2, e3 = 11, -4, -6

# Products of eigenvalues
print(f"\n  M₁ eigenvalue products at q=2:")
print(f"    e1 = {e1} = β₀")
print(f"    e2 = {e2} = -σ₁")
print(f"    e3 = {e3} = -Z_B")
print(f"    e1*e2 = {e1*e2} = -44")
print(f"    e1*e3 = {e1*e3} = -66")
print(f"    e2*e3 = {e2*e3} = 24 = 2·Z_A")
print(f"    e1*e2*e3 = {e1*e2*e3} = 264 = det(M₁)")
print(f"    e1+e2+e3 = {e1+e2+e3} = 1 = Tr(M₁)")
print(f"    e1²+e2²+e3² = {e1**2+e2**2+e3**2} = 173")
print(f"    e1²-e2²-e3² = {e1**2-e2**2-e3**2} = 69 = 3·23 = n_c·H(263)")

# Now check: does any combination give the backbones?
print(f"\n  Backbone tests against M₁ eigenvalue combinations:")

# u backbone = 50/13 = σ₂/N₊
# σ₂ = e1²+e2²+e3² - 2·e2·e3 = 173 - 48 = 125? No...
# σ₂ = 50 = Tr(B₂²). What about: e1-e2-e3 = 11+4+6 = 21? No.
# Actually σ₂ = 50 and N₊ = 13. Can we get these from M₁?
# e1 + 2 = 13 = N₊ !
# And σ₂ = ? Let's see: σ₂ = Tr(B₂²) = 50.
# From the inter-plane: Tr(M₁²) = e1²+e2²+e3² = 121+16+36 = 173
# 173 - 123 = 50 = σ₂? No: 173-123 is arbitrary
# But: e2·e3 = 24, and σ₂ = 2·e2·e3 + 2 = 50? 2·24+2=50 ✓ !!

print(f"    σ₂ = 2·e2·e3 + 2 = 2·{e2*e3} + 2 = {2*e2*e3 + 2}")
print(f"    σ₂ = 50? {2*e2*e3 + 2 == 50}")
print(f"    N₊ = e1 + 2 = {e1 + 2}")
print(f"    N₊ = 13? {e1 + 2 == 13}")
print(f"    u backbone = σ₂/N₊ = (2·e2·e3+2)/(e1+2) = {QQ(2*e2*e3+2)/QQ(e1+2)}")
print(f"    u backbone = 50/13? {QQ(2*e2*e3+2)/QQ(e1+2) == QQ(50)/QQ(13)}")

# d backbone = n_c² = 9
# n_c = 3 = number of planes (structural)
# But: (-e3 - e2·e3/e1) = 6 - 24/11 = 42/11? No.
# Actually: n_c² = (-e2-e3-e1+e1+e2+e3+9) = 9. Tautology.
# Better: from the block structure. Block 2 det = -n_c = -3.
# n_c² = (Block 2 det)² = 9. That's structural.
# Or: -e3 = Z_B = n_c! so n_c = factorial_inverse(Z_B)?
# Or simply: n_c = number of Miller planes = 3 (the independent set count)
print(f"\n    d backbone = n_c² = {n_c**2} (structural: n_c = # planes)")

# s backbone = 184 = rank·H(263) = 8·23
# Can we get 23 = H(263) from M₁?
# e1² - e2² - e3² = 121 - 16 - 36 = 69 = 3·23 = n_c·H(263) ✓
print(f"\n    e1² - e2² - e3² = {e1**2 - e2**2 - e3**2} = {n_c}·{e1**2 - e2**2 - e3**2}÷{n_c}")
h263_from_eigs = (e1**2 - e2**2 - e3**2) // n_c
print(f"    H(263) = (e1²-e2²-e3²)/n_c = {h263_from_eigs}")
print(f"    H(263) = 23? {h263_from_eigs == 23}")
print(f"    s backbone = rank·H(263) = {rank_E8}·{h263_from_eigs} = {rank_E8*h263_from_eigs}")
print(f"    s backbone = 184? {rank_E8*h263_from_eigs == 184}")

# c backbone = 2495 = σ₂² - S = 2500 - 5
# σ₂ = 2·e2·e3 + 2 (from above) = 50
# S = 5. Can we get S from M₁?
# e1 - e3 = 11 - (-6) = 17. e1 + e3 = 5 = S!
print(f"\n    S = e1 + e3 = {e1} + ({e3}) = {e1+e3}")
print(f"    S = 5? {e1 + e3 == 5}")
print(f"    σ₂² - S = {(2*e2*e3+2)**2} - {e1+e3} = {(2*e2*e3+2)**2 - (e1+e3)}")
print(f"    c backbone = 2495? {(2*e2*e3+2)**2 - (e1+e3) == 2495}")

# b backbone = 8180
# Let's try combinations
print(f"\n  Searching for b backbone = 8180:")
# e1³ = 1331. e2³ = -64. e3³ = -216.
# e1³ + e2³ + e3³ = 1051
# σ₃ = 34 (from matrix)
# 8180 / σ₃ = 240.588... not clean
# 8180 = 5·1636 = 5·4·409
# 8180 = σ₂·σ₃ - σ₅? = 50·34 - 284 = 1700 - 284 = 1416. No.
# 8180 = e1·e2²·e3² = 11·16·36 = 6336. No.
# 8180 / 4 = 2045 = 5·409 = S·409
# 8180 = σ₄ · 29 + ... = 278·29 = 8062 + 118. No.
# Try: (e2·e3)² · e1 + ... = 576·11 = 6336
# Or: σ₂³/...
# 8180 = 2·σ₂·(e1²-e3) = 2·50·(121+6) = 2·50·127? No = 12700
# Let me just check all simple polynomial combos
found_b = False
for a in range(-5, 6):
    for c_coeff in range(-5, 6):
        for d_coeff in range(-5, 6):
            val = a*e1**3 + c_coeff*e1*e2*e3 + d_coeff*(e2**2+e3**2)
            if val == 8180:
                print(f"    FOUND: {a}·e1³ + {c_coeff}·e1·e2·e3 + {d_coeff}·(e2²+e3²) = {val}")
                found_b = True
                break
        if found_b:
            break
    if found_b:
        break

if not found_b:
    # Try with σ₂
    for a in range(-20, 21):
        for c_coeff in range(-20, 21):
            val = a*sigma2 + c_coeff*e1
            if val == 8180:
                print(f"    σ₂-linear: {a}·σ₂ + {c_coeff}·e1 = {val}")

# t backbone = 337711
print(f"\n  Searching for t backbone = 337711:")
# 337711 / 11 = 30701 = ?
# 337711 / 13 = 25977.77... no
# 337711 = prime?
print(f"    337711 prime? {is_prime(337711)}")
print(f"    337711 factored: {factor(337711)}")

# Check: 337711 = sigma2^3 - ... = 125000 - ... no
# 337711 / sigma2 = 6754.22
# 337711 = e1^5 + ... = 161051 + ...
# Maybe it involves the FULL Brandt eigenvalues, not just M₁

# The actual Brandt eigenvalues
eigs_B2 = sorted([float(e) for e in B2.eigenvalues()], reverse=True)
print(f"\n  Full B₂(167) eigenvalues:")
for i, e in enumerate(eigs_B2):
    print(f"    λ_{i} = {e:.6f}")

# The characteristic polynomial of B₂(167)
cp = B2.charpoly()
print(f"\n  B₂(167) charpoly coefficients: {list(cp)}")
print(f"  det(B₂) = {B2.det()}")
print(f"  |det| = {abs(int(B2.det()))}")

# 8180 and 337711 from the charpoly?
cp_coeffs = list(cp)
print(f"\n  Charpoly coefficients:")
for i, c in enumerate(cp_coeffs):
    print(f"    a_{i} = {c}")

# Check if backbones are charpoly coefficients or products thereof
print(f"\n  8180 in charpoly? {8180 in [abs(int(c)) for c in cp_coeffs]}")
print(f"  337711 in charpoly? {337711 in [abs(int(c)) for c in cp_coeffs]}")

# Newton's identities: σ_k from charpoly coeffs
# p_k + c_1 p_{k-1} + ... + k c_k = 0
# Let's see what the higher walk counts give
print(f"\n  Higher walk counts:")
for k in range(1, 10):
    tr = int((B2**k).trace())
    print(f"    σ_{k} = Tr(B₂^{k}) = {tr}")

# Check: 8180 = any single higher walk count? or combination?
walks = {k: int((B2**k).trace()) for k in range(1, 10)}
print(f"\n  8180 from walk combinations:")
for k1 in range(1, 9):
    for k2 in range(k1, 9):
        if walks[k1] * walks[k2] == 8180:
            print(f"    σ_{k1}·σ_{k2} = {walks[k1]}·{walks[k2]} = 8180")
        diff = abs(walks[k1]*walks[k2] - 8180)
        if diff <= 20:
            print(f"    σ_{k1}·σ_{k2} = {walks[k1]}·{walks[k2]} = {walks[k1]*walks[k2]} (off by {diff})")

print("\nDONE")
