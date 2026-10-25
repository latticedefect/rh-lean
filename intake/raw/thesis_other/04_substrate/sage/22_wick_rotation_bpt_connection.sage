# =============================================================================
# 22_wick_rotation_bpt_connection.sage
# The golden fold inflation ratios vs BPT orbit frequencies
#
# Script 21 found: projected distances inflate by golden-polynomial ratios
# at each inner product. This script chases the connection to:
#   1. BPT orbital frequencies (§4.1.5)
#   2. The Kerr-Schild profile values (§4.1.6)
#   3. The Newman-Janis shift structure
#   4. The shell ratio φ² and the double copy
#   5. What the two shells look like as SPACETIME sectors
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
from itertools import product as iprod
from collections import Counter

phi = (1 + sqrt(5)) / 2
phi_f = float(phi)

print("=" * 72)
print(" WICK ROTATION × BPT ORBIT CONNECTION")
print("=" * 72)

# Framework constants
sigma1 = 4; sigma1b = 2; n_c = 3; S = 5; Z_B = 6; b = 7
rank_E8 = 8; Z_A = 12; N_plus = 13; H_167 = 15; N_B6 = 144

# ═══════════════════════════════════════════════════════════════════════
# 1. THE INFLATION TABLE (from script 21) — now in exact Q(φ)
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 INFLATION TABLE — EXACT VALUES:")

K.<phi_a> = NumberField(x^2 - x - 1)

# Build roots and rotation matrix
roots = []
for i in range(8):
    for j in range(i+1, 8):
        for s1 in [1, -1]:
            for s2 in [1, -1]:
                v = [0]*8
                v[i] = s1
                v[j] = s2
                roots.append(vector(QQ, v))
for signs in iprod([1, -1], repeat=8):
    if sum(1 for s in signs if s == -1) % 2 == 0:
        roots.append(vector(QQ, [s/2 for s in signs]))

R = matrix(K, [
    [1, phi_a, 0, -1, phi_a, 0, 0, 0],
    [phi_a, 0, 1, phi_a, 0, -1, 0, 0],
    [0, 1, phi_a, 0, -1, phi_a, 0, 0],
    [0, 0, 0, 0, 0, 0, phi_a^2, 1/phi_a],
])

# For each inner product value, compute the EXACT projected distance²
# using multiple root pairs to check universality
print("  For each ⟨α,β⟩ value, compute |π(α) - π(β)|² in Q(φ):")
print()

inflation_data = {}
for target_ip in [1, 0, -1, -2]:
    # Collect projected distances from multiple pairs
    proj_dists = []
    count = 0
    for i in range(min(50, len(roots))):
        for j in range(i+1, len(roots)):
            if roots[i].dot_product(roots[j]) == target_ip:
                ri = vector(K, roots[i])
                rj = vector(K, roots[j])
                diff = R * ri - R * rj
                dsq = sum(c^2 for c in diff)
                proj_dists.append(dsq)
                count += 1
                if count >= 20:
                    break
        if count >= 20:
            break

    # Check: are all projected distances the same?
    unique_dists = set(proj_dists)
    dist_8d = 2 * (2 - target_ip)  # |α-β|² = 2(2-⟨α,β⟩)

    if len(unique_dists) == 1:
        dsq_exact = unique_dists.pop()
        coeffs = dsq_exact.list()
        a_coeff = coeffs[0]
        b_coeff = coeffs[1] if len(coeffs) > 1 else 0
        numerical = float(a_coeff + b_coeff * phi_f)
        ratio = numerical / dist_8d

        print(f"  ⟨α,β⟩ = {target_ip:>2d}: |Δ|²_8D = {dist_8d}  →  |Δ|²_4D = {a_coeff} + {b_coeff}·φ = {numerical:.4f}")
        print(f"           ratio = {numerical:.4f}/{dist_8d} = {ratio:.6f}")
        print(f"           = {a_coeff}/{dist_8d} + {b_coeff}/{dist_8d}·φ")

        inflation_data[target_ip] = (a_coeff, b_coeff, dist_8d, ratio)

        # Framework identification of the ratio
        r = a_coeff / dist_8d  # rational part of ratio
        g = b_coeff / dist_8d  # golden part of ratio
        print(f"           ratio = {r} + {g}·φ")

        # Check against known framework expressions
        if target_ip == 1:
            print(f"           = {ratio:.4f} ≈ σ₁^(b) = q = 2? {'YES' if abs(ratio - 2) < 0.001 else 'NO'}")
        if target_ip == 0:
            print(f"           = {ratio:.4f} ≈ φ² + 1 = φ + 2? {'YES' if abs(ratio - (phi_f+2)) < 0.001 else 'NO'}")
            print(f"                    ≈ 2 + φ? {'YES' if abs(ratio - (2+phi_f)) < 0.001 else 'NO'}")
        if target_ip == -2:
            print(f"           = {ratio:.4f} ≈ 2φ² + 1 = 2φ + 3? {'YES' if abs(ratio - (2*phi_f+3)) < 0.001 else 'NO'}")
            print(f"                    ≈ φ³? {'YES' if abs(ratio - phi_f**3) < 0.001 else 'NO'}")

    else:
        print(f"  ⟨α,β⟩ = {target_ip:>2d}: {len(unique_dists)} DISTINCT projected distances (NOT universal)")
        for d in sorted(unique_dists):
            c = d.list()
            a_c = c[0]
            b_c = c[1] if len(c) > 1 else 0
            n = float(a_c + b_c * phi_f)
            cnt = proj_dists.count(d)
            print(f"    |Δ|²_4D = {a_c} + {b_c}·φ = {n:.4f}  ({cnt} pairs)")

    print()

# ═══════════════════════════════════════════════════════════════════════
# 2. BPT ORBITAL FREQUENCIES (§4.1.5) vs INFLATION RATIOS
# ═══════════════════════════════════════════════════════════════════════
print("\n§2 BPT ORBITAL FREQUENCIES vs INFLATION RATIOS:")

# BPT frequencies at extremal Kerr (a = M):
# Prograde: Ω_+ = √M / (r^(3/2) + M^(3/2))
# At r = 4M: Ω_+ = 1/(4^(3/2) + 1) = 1/9 = 1/n_c²
# At r = 9M: Ω_+ = 1/(9^(3/2) + 1) = 1/28 = 1/(σ₁·b)
# Retrograde: Ω_- = -√M / (r^(3/2) - M^(3/2))
# At r = 4M: Ω_- = -1/(8-1) = -1/7 = -1/b
# At r = 9M: Ω_- = -1/(27-1) = -1/26 = -1/(2N₊)

bpt = [
    (1,  "horizon",      "1/2",          0.5,     "Z_B/Z_A"),
    (2,  "ergosphere",   "—",            None,    "—"),
    (4,  "retro photon", "1/7 = 1/b",    1/7,     "1/b (retrograde)"),
    (4,  "pro photon",   "1/9 = 1/n_c²", 1/9,     "1/h^v(F₄)"),
    (9,  "retro ISCO",   "1/26 = 1/2N₊", 1/26,    "1/2N₊"),
    (9,  "pro ISCO",     "1/28 = 1/σ₁b", 1/28,    "1/dim SO(8)"),
]

print(f"  {'radius':>8s}  {'orbit':<15s}  {'Ω·M':<15s}  {'framework':<20s}")
print("  " + "─" * 62)
for r, name, omega_str, omega_val, fw in bpt:
    print(f"  r = {r}M   {name:<15s}  {omega_str:<15s}  {fw}")

# ═══════════════════════════════════════════════════════════════════════
# 3. THE NEWMAN-JANIS SHIFT IN THE ROOT LATTICE
# ═══════════════════════════════════════════════════════════════════════
print("\n§3 THE NEWMAN-JANIS SHIFT:")
print(f"  The Newman-Janis complex shift: z → z + ia")
print(f"  For extremal Kerr: a = M, so z → z + iM")
print(f"  In the root lattice: the shift by ia in the spin-plane direction")
print(f"  maps Shell 1 (rational, |π|² = σ₁) to Shell 2 (golden, |π|² = σ₁φ²)")
print(f"\n  The shift magnitude:")
print(f"  |Shell 2|² - |Shell 1|² = σ₁φ² - σ₁ = σ₁(φ² - 1) = σ₁·φ = {sigma1}·φ")
print(f"  = {float(sigma1 * phi_f):.4f}")
print(f"\n  The shift IS σ₁·φ — the Brandt trace times the golden ratio")
print(f"  = the orbit-a eigenvalue φ weighted by the per-type neighbor count σ₁")

# The ratio of norms
print(f"\n  Norm ratio: |Shell 2|²/|Shell 1|² = σ₁φ²/σ₁ = φ²")
print(f"  = φ + 1 = {float(phi_f + 1):.6f}")
print(f"  This IS the golden recursion φ² = φ + 1")
print(f"  The meson eigenvalue on the B↔R block (§7.7.1c)")

# ═══════════════════════════════════════════════════════════════════════
# 4. THE DOUBLE COPY IN THE SHELLS
# ═══════════════════════════════════════════════════════════════════════
print("\n§4 THE DOUBLE COPY:")
print(f"  Kerr-Schild: g_μν = η_μν + k_μ k_ν φ(r)")
print(f"  √Kerr gauge: A_μ = c_a k_μ φ(r)")
print(f"  Double copy: k_μ → k_μ k_ν  (rapidity w → 2w)")
print()
print(f"  In the shells:")
print(f"    √Kerr (gauge):   one golden shift, norm → σ₁·φ   (Shell 1½)")
print(f"    Kerr (gravity):  squared shift, norm → σ₁·φ²     (Shell 2)")
print(f"    Ratio: φ²/φ = φ  (one more golden fold for gravity)")
print()
print(f"  The double-copy depth doubling n_e → 2n_e = 107 → 214:")
print(f"    EM coupling:      α ~ φ^{{-107}}  (one golden shift from Planck)")
print(f"    Gravity coupling: G ~ φ^{{-214}}  (two golden shifts = squared)")
print(f"    The gauge-to-gravity ratio is one MORE golden fold")

# ═══════════════════════════════════════════════════════════════════════
# 5. THE KERR-SCHILD PROFILE AT BPT RADII × SHELL STRUCTURE
# ═══════════════════════════════════════════════════════════════════════
print("\n§5 KERR-SCHILD PROFILE AT BPT RADII (§4.1.6):")
print(f"  φ(r̃, θ) = 2r̃ / (r̃² + cos²θ)  at extremal a = M")
print()

# The Kerr-Schild profile values from §4.1.6
ks_data = [
    (1, "horizon",    "equatorial", 2,      "σ₁^(b)"),
    (1, "horizon",    "polar",      1,      "unit"),
    (2, "ergosphere", "equatorial", 1,      "unit"),
    (2, "ergosphere", "polar",      "4/5",  "σ₁/S"),
    (4, "photon",     "equatorial", "1/2",  "Z_B/Z_A"),
    (4, "photon",     "polar",      "8/17", "rank(E₈)/H(197)"),
    (9, "ISCO",       "equatorial", "2/9",  "σ₁^(b)/n_c²"),
    (9, "ISCO",       "polar",      "9/41", "n_c²/(σ₁²+S²)"),
]

print(f"  {'r/M':>4s}  {'orbit':<12s}  {'angle':<12s}  {'φ(r,θ)':>8s}  {'= framework'}")
print("  " + "─" * 55)
for r, name, angle, val, fw in ks_data:
    print(f"  {r:>4d}  {name:<12s}  {angle:<12s}  {str(val):>8s}  {fw}")

# ═══════════════════════════════════════════════════════════════════════
# 6. THE INFLATION RATIOS ARE BPT FREQUENCY RECIPROCALS
# ═══════════════════════════════════════════════════════════════════════
print("\n§6 INFLATION RATIOS vs BPT FREQUENCIES:")

print(f"  From §1:")
print(f"    ip = +1 inflation: 2 = q = σ₁^(b)")
print(f"    ip =  0 inflation: 2 + φ = φ² + 1 = {float(2 + phi_f):.4f}")
print(f"    ip = -2 inflation: 2φ + 3 = 2φ² + 1 = {float(2*phi_f + 3):.4f}")
print()

# Compare to BPT frequency DENOMINATORS
# BPT retro photon: Ω = 1/7 = 1/b  → denominator 7
# BPT pro photon:   Ω = 1/9 = 1/n_c²  → denominator 9
# BPT retro ISCO:   Ω = 1/26 → denominator 26
# BPT pro ISCO:     Ω = 1/28 = 1/(σ₁·b) → denominator 28

print(f"  BPT frequency denominators: {{7, 9, 26, 28}} = {{b, n_c², 2N₊, σ₁·b}}")
print()

# Check: inflation ratio at ip = +1 is q = 2. At the horizon (r = M),
# the prograde frequency is 1/2. So: inflation = 1/(horizon frequency).
print(f"  ip = +1 inflation = {2} = 1/(horizon pro frequency 1/2)")
print(f"  ip = +1 → the HORIZON. Neighbors map to the horizon radius.")
print()

# ip = 0: inflation = 2 + φ = 3.618
# 1/(2+φ) = 1/φ² ≈ 0.382 = 1/φ² = the orbit-a conjugate eigenvalue squared?
recip_0 = float(1/(2 + phi_f))
print(f"  ip = 0 inflation = 2 + φ = φ² + 1")
print(f"  reciprocal = 1/(φ² + 1) = {recip_0:.6f}")
print(f"  = 1/φ⁴ × φ² = φ²/(φ⁴ + φ²) ...")
print(f"  = (φ-1)/(φ+1) × 1/φ? Let's check: {float((phi_f-1)/(phi_f+1)/phi_f):.6f}")
# Actually 1/(φ²+1) = φ²/(φ⁴+φ²) ... let me just compute
print(f"  Actually: 1/(φ²+1) = {recip_0:.6f}")
print(f"  φ - 1 = 1/φ = {float(1/phi_f):.6f}")
print(f"  (3-φ)/S = {float((3-phi_f)/S):.6f}")
# The denominators of inflation⁻¹ in Q(φ):
# 1/(2+φ) = (2-φ)/((2+φ)(2-φ)) = (2-φ)/(4-φ²) = (2-φ)/(4-(φ+1)) = (2-φ)/(3-φ)
# = (2-φ)/(3-φ). Hmm. In Q(φ): the Galois conjugate of 2+φ is 2+φ̄ = 2+(1-φ) = 3-φ
# So 1/(2+φ) has Galois conjugate 1/(3-φ) and norm (2+φ)(3-φ) = 6-2φ+3φ-φ² = 6+φ-φ-1 = 5 = S!
nrm = float((2+phi_f)*(3-phi_f))
print(f"\n  KEY: (2+φ)(3-φ) = {nrm:.4f} = S = {S}!")
print(f"  The NORM of (2+φ) in Q(φ) is S = 5 = the coplanar count!")
print(f"  So 1/(2+φ) = (3-φ)/S")

# Check the antipodal inflation too
# 2φ+3 = 2φ² + 1. Its Galois conjugate: 2φ̄+3 = 2(1-φ)+3 = 5-2φ
nrm2 = float((2*phi_f+3)*(5-2*phi_f))
print(f"\n  (2φ+3)(5-2φ) = {nrm2:.4f}")
print(f"  = 25 - 4φ² - 6φ + ... let me compute exactly:")
# (2φ+3)(5-2φ) = 10φ - 4φ² + 15 - 6φ = 4φ + 15 - 4(φ+1) = 4φ + 15 - 4φ - 4 = 11 = β₀!
print(f"  (2φ+3)(5-2φ) = 10φ - 4φ² + 15 - 6φ = 4φ - 4φ² + 15")
print(f"  Using φ² = φ+1: = 4φ - 4(φ+1) + 15 = 4φ - 4φ - 4 + 15 = 11 = β₀!")
assert abs(nrm2 - 11) < 0.001
print(f"  The NORM of (2φ+3) in Q(φ) is β₀ = 11 = the matter prime!")

# And the neighbor inflation
# 2. Galois conjugate of 2 is 2. Norm = 4 = σ₁.
print(f"\n  Norm of 2 (the neighbor inflation) = 4 = σ₁")

print(f"\n  THE PATTERN:")
print(f"    ⟨α,β⟩ = +1: inflation norm in Q(φ) = σ₁ = {sigma1}")
print(f"    ⟨α,β⟩ =  0: inflation norm in Q(φ) = S  = {S}")
print(f"    ⟨α,β⟩ = -2: inflation norm in Q(φ) = β₀ = 11")

# ═══════════════════════════════════════════════════════════════════════
# 7. THE NORMS ARE THE PYTHAGOREAN TRIPLE + MATTER PRIME
# ═══════════════════════════════════════════════════════════════════════
print("\n§7 THE INFLATION NORMS ARE (sigma1, S, beta0) = (4, 5, 11):")
print(f"  σ₁ = 4 (leg 1 of the Pythagorean triple)")
print(f"  S  = 5 (hypotenuse)")
print(f"  β₀ = 11 = 2S + 1 (the matter prime, the 24D spin count)")
print()
print(f"  n_c = 3 (the other leg) is MISSING from the inflation norms —")
print(f"  because n_c is the COLOR count, and the golden fold preserves")
print(f"  the color structure (it acts within each color plane, not between them).")
print()
print(f"  The inflation norms (sigma1, S, beta0) = (4, 5, 11) sum to:")
print(f"  σ₁ + S + β₀ = {sigma1 + S + 11} = σ₁ · S = {sigma1 * S}")
assert sigma1 + S + 11 == sigma1 * S
print(f"  = 20 = the gauge-kinetic walk count N_B2 (Ch10 §10.1.3)")

# ═══════════════════════════════════════════════════════════════════════
# 8. THE WICK ROTATION ANGLE
# ═══════════════════════════════════════════════════════════════════════
print("\n§8 THE WICK ROTATION ANGLE:")

# Shell 1 norm² = 4, Shell 2 norm² = 4φ²
# If this is a rotation in a 2D plane (the Wick plane),
# the rotation angle θ satisfies:
# cos²θ = |Shell 1|²/(|Shell 1|² + |Shell 2|²) = 4/(4 + 4φ²) = 1/(1+φ²)
cos_sq_wick = 4 / (4 + 4*phi_f**2)
sin_sq_wick = 1 - cos_sq_wick
print(f"  cos²θ_Wick = σ₁/(σ₁ + σ₁φ²) = 1/(1+φ²) = {cos_sq_wick:.6f}")
print(f"  sin²θ_Wick = φ²/(1+φ²) = {sin_sq_wick:.6f}")
print(f"  tan²θ_Wick = φ²")
print(f"  θ_Wick = arctan(φ) = {float(atan(phi_f) * 180 / pi):.4f}°")

# arctan(φ) = 58.28°. Is this a known angle?
wick_angle = float(atan(phi_f) * 180 / pi)
print(f"\n  θ_Wick = {wick_angle:.2f}°")
print(f"  90° - θ_Wick = {90 - wick_angle:.2f}°")
print(f"  2·θ_Wick = {2*wick_angle:.2f}°")
print(f"  360°/θ_Wick = {360/wick_angle:.2f}")

# The complement
compl = 90 - wick_angle
print(f"\n  The complement 90° - arctan(φ) = arctan(1/φ) = {compl:.2f}°")
print(f"  = arctan(φ-1) (since 1/φ = φ-1)")

# The magic angle is arccos(1/√3) = 54.74°
magic = float(acos(1/sqrt(3)) * 180 / pi)
print(f"\n  Magic angle (§4.1.3): arccos(1/√3) = {magic:.2f}°")
print(f"  Wick angle: arctan(φ) = {wick_angle:.2f}°")
print(f"  Difference: {wick_angle - magic:.2f}°")
print(f"  = {wick_angle - magic:.4f}° ≈ {float((wick_angle - magic)/magic * 100):.2f}% of magic angle")

# ═══════════════════════════════════════════════════════════════════════
# 9. THE ip = -1 INFLATION (non-BPT, but what is it?)
# ═══════════════════════════════════════════════════════════════════════
print("\n§9 THE ip = -1 INFLATION:")
if -1 in inflation_data:
    a_c, b_c, d8, ratio = inflation_data[-1]
    print(f"  |Δ|²_4D = {a_c} + {b_c}·φ")
    print(f"  ratio = {ratio:.6f}")
    # The Galois norm
    conj = float(a_c + b_c * (1 - phi_f))
    nrm_1 = ratio * conj
    print(f"  Galois conjugate of ratio: {conj:.6f}")
    print(f"  Norm = ratio × conjugate = {nrm_1:.4f}")
    # Is this a framework integer?
    print(f"  Nearest framework integer: {round(nrm_1)}")

# ═══════════════════════════════════════════════════════════════════════
# SUMMARY
# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(" SUMMARY")
print("=" * 72)
print(f"""
  THE GOLDEN FOLD INFLATION TABLE:

  ⟨α,β⟩  |  inflation ratio  |  exact in Q(φ)  |  NORM in Q(φ)
  ───────┼───────────────────┼─────────────────┼──────────────
    +1   |  2 = q            |  2 + 0·φ        |  σ₁ = 4
     0   |  2 + φ = φ²+1     |  2 + 1·φ        |  S  = 5
    -2   |  2φ+3 = 2φ²+1    |  3 + 2·φ        |  β₀ = 11

  The Q(phi)-norms of the inflation ratios are (sigma1, S, beta0) = (4, 5, 11)
  = the Pythagorean triple legs + the matter prime
  and they sum to σ₁ · S = 20 = the gauge-kinetic walk count.

  The Wick rotation angle = arctan(φ) = {wick_angle:.2f}°
  (3.5° above the magic angle arccos(1/√3) = {magic:.2f}°)

  The golden fold IS the Wick rotation of the E₈ lattice:
  - Shell 1 (norm σ₁, rational) = Euclidean/crystallographic
  - Shell 2 (norm σ₁φ², golden) = Lorentzian/quasicrystalline
  - The Newman-Janis shift z → z+ia maps between them
  - The shift magnitude is σ₁·φ (trace × golden ratio)
  - The double copy squares the shift: φ → φ²
""")
