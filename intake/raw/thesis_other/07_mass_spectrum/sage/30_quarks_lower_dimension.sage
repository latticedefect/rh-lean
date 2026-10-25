"""
Quarks as lower-dimensional (more compressed) jitterbug states.
2026-06-25

The jitterbug compresses: cuboctahedron (d=3, t=1) → icosahedron (golden) →
octahedron (d=2 effective) → 2D → 1D → point.

If quarks are MORE compressed (deeper gravity) than leptons, they live at a
LOWER effective dimension. The extremality ratio r+/a = 1/sqrt(d-3) changes
with effective d:

  d=8:  1/sqrt(5) = golden  (the full cell — leptons, photon)
  d=5:  1/sqrt(2)           (the Koide/Hashimoto sqrt(2) — quarks?)
  d=4:  1/1 = 1             (maximally compressed)

Does each quark's mass come from its effective dimension on the jitterbug?
"""

import math
from sage.all import *

phi_f = (1 + math.sqrt(5)) / 2
ln_phi = math.log(phi_f)
m_e = 0.51099895

# ─── §1. Extremality ratio at each effective dimension ────────────────────

print("=" * 72)
print("§1. EXTREMALITY RATIO vs EFFECTIVE DIMENSION")
print("=" * 72)

print(f"\n  The Myers-Perry extremality ratio r₊/a = 1/√(d-3):")
print(f"  {'d':>3s}  {'D=d-3':>5s}  {'r₊/a':>10s}  {'(r₊/a)²':>10s}  {'reading':>30s}")
print("  " + "-" * 65)

for d in range(4, 33):
    D = d - 3
    ratio = 1 / math.sqrt(D)
    ratio_sq = 1.0 / D

    reading = ""
    if D == 1: reading = "d=4: maximally compressed"
    elif D == 2: reading = f"d=5: 1/√2 = Koide/trapping threshold"
    elif D == 5: reading = f"d=8: 1/√5 = GOLDEN (the cell)"
    elif D == 13: reading = f"d=16: 1/√13 = heterotic"
    elif D == 21: reading = f"d=24: 1/√21 = Leech"
    elif D == 3: reading = f"d=6: 1/√3 = magic angle"
    elif D == 4: reading = f"d=7: 1/2"
    elif D == 7: reading = f"d=10: 1/√7 = 1/√b"
    elif D == 8: reading = f"d=11: 1/√8 = 1/(2√2)"
    elif D == 9: reading = f"d=12: 1/3 = 1/n_c"
    elif D == 12: reading = f"d=15: 1/√12 = 1/√Z_A"

    if reading:
        print(f"  {d:3d}  {D:5d}  {ratio:10.6f}  {ratio_sq:10.6f}  {reading}")

# ─── §2. The jitterbug compression ladder ────────────────────────────────

print("\n" + "=" * 72)
print("§2. JITTERBUG COMPRESSION: what t-value gives each quark?")
print("=" * 72)

# The jitterbug parameter t: cuboctahedron at t=1, icosahedron at t=φ,
# octahedron at t=0.
# Coordination: cuboctahedron 12 NN, icosahedron 12 (5 NN), octahedron 6

# At each jitterbug t, the coordination changes.
# The quark's effective coordination should determine its mass.

# Light quarks are confined to one Miller plane with 4 in-plane neighbors.
# This is LESS than the cuboctahedron's 12.
# Effective coordination for quarks: σ₁ = 4 (one plane)

# What jitterbug t gives coordination 4?
# The cuboctahedron has 4 mutual NNs per neighbor.
# The octahedron (t=0) has 4 neighbors per vertex.

print(f"""
  Jitterbug t-values and coordination:
    t = φ ≈ 1.618   icosahedron:  5 NN per vertex, total 12
    t = 1            cuboctahedron: 4 NN per vertex, total 12
    t = 1/φ ≈ 0.618  small icosahedron: golden conjugate
    t = 0            octahedron: 4 NN per vertex, total 6

  Quark single-plane coordination = σ₁ = 4
  This matches BOTH the cuboctahedron mutual-NN count AND the octahedron

  The effective dimension for each quark:
""")

# If the quark's φ-depth is related to the extremality at effective d:
# m_q = m_e · φ^(f(d_eff))
# At d_eff = 8: the full cell, φ exponent from √5
# At d_eff = 5: the Koide/sqrt(2) compression, φ exponent from √2

# For each quark, what d_eff reproduces its mass?
pdg = [('u', 2.16), ('d', 4.67), ('s', 93.4), ('c', 1275), ('b', 4180), ('t', 172570)]

for qn, qm in pdg:
    depth = math.log(qm / m_e) / ln_phi
    # If depth = D * something, what D?
    # Try: depth = D = d-3 for some d
    d_eff = depth + 3
    print(f"  {qn}: φ-depth = {depth:.3f}, naive d_eff = {d_eff:.3f}")

# ─── §3. The compression discriminant D as the φ-depth ──────────────────

print("\n" + "=" * 72)
print("§3. THE COMPRESSION DISCRIMINANT D = d-3 as φ-depth source")
print("=" * 72)

# The fraction ladder numerators divided by S=5 give the φ-depths
# What if the NUMERATOR is the discriminant D at some effective d?
# Numerators: 15, 23, 54, 144, 56, 133
# D = d-3 for these: d = 18, 26, 57, 147, 59, 136 — not obviously meaningful

# Try instead: the DENOMINATOR S=5 IS D at d=8 (the golden cell)
# The quark sees the golden discriminant D=5 in the denominator
# because it's compressed WITHIN the d=8 cell

print(f"""
  The golden discriminant D = 5 appears as the DENOMINATOR for light quarks.
  This means: light quarks divide by the cell's own discriminant.

  For the full cell (leptons, photon):
    discriminant D = 5, extremality = 1/√5 = golden

  For a quark on one plane (compressed):
    still D = 5 in denominator (the cell is still 8D)
    but numerator = what the quark can see from its compressed position

  Numerator = class number or walk count on the ACCESSIBLE sector
  Denominator = D = 5 = the cell's full golden discriminant

  The fraction depth/5 means: "this many modes visible per golden fold"
""")

# ─── §4. Laminated ladder compression ────────────────────────────────────

print("=" * 72)
print("§4. LAMINATED LADDER: quark at each compression rung")
print("=" * 72)

# The laminated ladder from ch4 §4.4.4:
# dim 24: Leech (196560) → dim 16: Barnes-Wall (4320) → dim 8: E₈ (240)
# → dim 4: D₄ (24) → dim 3: FCC (12) → dim 2: hex (6) → dim 1: Z (2)

lam_ladder = [
    (24, "Leech", 196560),
    (16, "Barnes-Wall", 4320),
    (8,  "E₈", 240),
    (4,  "D₄/24-cell", 24),
    (3,  "FCC", 12),
    (2,  "hexagonal", 6),
    (1,  "Z", 2),
]

print(f"\n  Laminated ladder:")
for d, name, kiss in lam_ladder:
    D = d - 3 if d > 3 else 0
    ratio_str = f"1/√{D}" if D > 0 else "—"
    print(f"    d={d:2d} ({name:12s}): kissing = {kiss:6d}, D={D}, r₊/a = {ratio_str}")

# Which rung does each quark sit at?
# Quark coordination: σ₁ = 4 per plane
# 4 = D₄ kissing / Z_B = 24/6  (the 24-cell layer, partially accessed)
# Or: 4 = FCC mutual NN count

print(f"""
  Quark per-plane coordination σ₁ = 4:
    This sits between d=3 (kissing 12) and d=4 (kissing 24)
    The quark's effective rung is the d=4 D₄ lattice, partially accessed

  The D₄ lattice has kissing number 24 = 2·Z_A
    Per plane: 24/6 = 4 = σ₁ (six square faces, each with 4 vertices)

  So a quark is a D₄-lattice excitation seen from one face:
    Full D₄: 24 neighbors (the 24-cell polytope)
    One face of the 24-cell: 4 neighbors = σ₁

  This IS the dimensional compression:
    Lepton: d=8 (E₈, kissing 240, full golden cell)
    Quark:  d=4 (D₄, kissing 24, one face = σ₁ = 4)
    Proton: d=3 (FCC, kissing 12, three quarks close the cube)
""")

# ─── §5. Kissing number ratios as mass ratios ───────────────────────────

print("=" * 72)
print("§5. KISSING NUMBER RATIOS → quark mass structure")
print("=" * 72)

# K(d=8)/K(d=4) = 240/24 = 10 = T₄ (the 4th triangular number)
# K(d=8)/K(d=3) = 240/12 = 20 = σ₁·S = N_B2
# K(d=4)/K(d=3) = 24/12 = 2 = σ₁^(b) = q

print(f"  Kissing number ratios:")
print(f"    K(8)/K(4) = 240/24 = {240//24} = T₄ (4th triangular)")
print(f"    K(8)/K(3) = 240/12 = {240//12} = σ₁·S = N_B2")
print(f"    K(4)/K(3) = 24/12  = {24//12}  = q = σ₁^(b)")
print(f"    K(8)/K(2) = 240/6  = {240//6}  = |Φ(E₈)|/Z_B")
print(f"    K(8)/K(1) = 240/2  = {240//2}  = |2I| = Σm_i")

# What if the quark mass ratio to the electron IS the kissing ratio
# at their respective compressed dimension?

# m_q/m_e ~ φ^(K(d_q)/something)

# Try: the strange quark at d=4 sees K(4)=24=2Z_A neighbors
# m_s/m_e = φ^(54/5) ≈ 183
# log_φ(K(8)/K(4)) = log_φ(10) = 4.785
# Hmm, 10 is not directly a quark depth...

# Better: the RATIO of bridge formulas
# Full bridge at d=8: 2·4^k + 112 = 144 at k=2
# D₄ bridge at d=4: 2·4^k = 32 at k=2 (no cross-plane term)
# Bridge ratio: 144/32 = 4.5 = n_c²/2

print(f"\n  Bridge formula at each compression level (k=2):")
print(f"    d=8 (full):    2·4² + 112 = 144 = Z_A² (the α cavity)")
print(f"    d=4 (D₄/quark): 2·4² = 32 = 2σ₁² (in-plane only)")
print(f"    d=3 (FCC):      2·4¹ = 8 = rank(E₈) (surface)")
print(f"    d=2 (hex):      2·4⁰ = 2 = q (the flip)")
print(f"\n    144/32 = {144/32} = n_c²/2 = 9/2")
print(f"    144/8  = {144//8} = h(E₇) = Z_A + Z_B")
print(f"    32/8   = {32//8} = σ₁")

# The quark-to-lepton mass ratio should involve 144/32 = 9/2
# m_quark / m_lepton ~ φ^(something/9×2) ?

# ─── §6. Search: what d_eff per quark reproduces its mass? ──────────────

print("\n" + "=" * 72)
print("§6. SEARCH: effective dimension per quark from mass")
print("=" * 72)

# If m_q = m_e · (K(d_eff)/K(d_0))^α for some d_0 and exponent...
# Or: m_q = m_e · φ^(f(K(d_eff)))

# Let's just compute: for each quark, what kissing number K gives
# φ^(K/S) = m_q/m_e ? → K = S · log_φ(m_q/m_e)

print(f"\n  If φ-depth = K/S where K is an effective kissing number:")
for qn, qm in pdg:
    depth = math.log(qm / m_e) / ln_phi
    K_eff = depth * 5  # denominator S = 5
    print(f"    {qn}: K_eff = S × depth = {K_eff:.2f}")

    # Is K_eff close to a known kissing number?
    known_K = [(1,2), (2,6), (3,12), (4,24), (5,40), (6,72), (7,126), (8,240)]
    for dim, K in known_K:
        if abs(K_eff - K) / K < 0.15:
            print(f"         *** close to K({dim}) = {K} (dev {abs(K_eff-K)/K*100:.1f}%)")

# ─── §7. The triality structure ──────────────────────────────────────────

print("\n" + "=" * 72)
print("§7. D₄ TRIALITY AND THE THREE QUARK GENERATIONS")
print("=" * 72)

print(f"""
  D₄ has a UNIQUE property: triality — the outer automorphism group is S₃,
  permuting the vector rep (8_v), spinor (8_s), and conjugate spinor (8_c).

  D₄ kissing number 24 = 8_v + 8_s + 8_c

  The three light quarks might be the THREE triality sectors of D₄:
    u = 8_v (vector — the simplest representation, φ³)
    d = 8_s (spinor — requires one double cover, φ⁴)
    s = 8_c (conjugate spinor — furthest from vector, φ⁹)

  The heavy quarks then climb ABOVE D₄ into E₇→E₈ territory.

  Note: the quark fraction numerators:
    u: 15 = H(167) = dim SU(4) adj = the full vacuum module
    d: 23 = H(263) = 7th E₈ Coxeter exponent
    s: 54 = Q_b'(1) = 2·dim J₃(O) = 2·27

  The product 15 × 23 × 54 = 18630 = 2·3·5·(some)
  The sum 15 + 23 + 54 = 92 = 4·23 = σ₁·H(263)
""")

# Check the product and sum
print(f"  15 × 23 × 54 = {15*23*54}")
print(f"  = 2 × 3 × 5 × 621 = 2 × 3 × 5 × 3 × 207 = 2 × 3² × 5 × 207")
print(f"  = 2 × 3² × 5 × 9 × 23 = 2 × 3⁴ × 5 × 23")
fac = factor(15*23*54)
print(f"  factored: {fac}")

print(f"\n  15 + 23 + 54 = {15+23+54}")
print(f"  = 4 × 23 = σ₁ × H(263)")
print(f"  The sum of the three light-quark numerators IS the Brandt trace")
print(f"  times the muon class number")

print("\n\nDONE — exploratory search on quark compression")
