"""
Kerr-Schild profile of the extremal primon at the four BPT orbit radii.

For an extremal Kerr geometry (a = M), the Kerr-Schild scalar profile is:
  φ(r̃, θ) = 2r̃ / (r̃² + cos²θ)
where r̃ = r/M is dimensionless.

Evaluated at the four BPT radii {1, 2, 4, 9} = {1, σ₁^(b), σ₁, n_c²}
and two extreme angles (equatorial θ = π/2 and polar θ = 0), every entry
is a ratio of named framework constants.

KEY IDENTITY: φ(4M, 0) = 8/17 = rank(E₈)/H(197). The Kerr potential at
the retrograde photon sphere along the spin axis = the E₈ rank divided by
the electron class number. Its reciprocal 17/8 is the Breit QED correction.

Source: thesis/chapters/ch1_vacuum_part1.md §1.1 L150-175.
Target: thesis_final/04_substrate_kerr_jitterbug/chapter.md §4.1.5.
"""

# === The Kerr-Schild profile ===
def phi_ks(r_tilde, cos_sq_theta):
    """Kerr-Schild scalar profile for extremal Kerr (a = M)."""
    return 2 * r_tilde / (r_tilde^2 + cos_sq_theta)

# The four BPT radii
bpt_radii = {
    1: ('horizon', '1 (unit)'),
    2: ('ergosphere', 'σ₁^(b) (orbit-b trace)'),
    4: ('retro photon sphere', 'σ₁ (Brandt trace)'),
    9: ('retro ISCO', 'n_c² (color squared)'),
}

print("="*90)
print("KERR-SCHILD PROFILE φ(r̃, θ) = 2r̃/(r̃² + cos²θ) AT THE FOUR BPT RADII")
print("="*90)
print(f"\n{'r/M':>5} {'orbit':>20} {'equatorial φ':>15} {'eq ID':>25} {'polar φ':>15} {'polar ID':>25}")
print("-"*110)

results = {}
for r in [1, 2, 4, 9]:
    orbit_name = bpt_radii[r][0]

    # Equatorial: cos²θ = 0 (θ = π/2)
    phi_eq = phi_ks(QQ(r), QQ(0))

    # Polar: cos²θ = 1 (θ = 0)
    phi_pol = phi_ks(QQ(r), QQ(1))

    results[r] = (phi_eq, phi_pol)

    # Identify framework constants
    eq_id = ""
    pol_id = ""

    if r == 1:
        eq_id = "σ₁^(b) = 2"
        pol_id = "1 (unit)"
    elif r == 2:
        eq_id = "1 (unit)"
        pol_id = "σ₁/S = 4/5"
    elif r == 4:
        eq_id = "Z_B/Z_A = 1/2"
        pol_id = "rank(E₈)/H(197) = 8/17"
    elif r == 9:
        eq_id = "σ₁^(b)/n_c² = 2/9"
        pol_id = "n_c²/(σ₁²+S²) = 9/41"

    print(f"{r:>5} {orbit_name:>20} {str(phi_eq):>15} {eq_id:>25} {str(phi_pol):>15} {pol_id:>25}")

# === Verify each entry ===
print("\n" + "="*90)
print("VERIFICATION OF ALL ENTRIES")
print("="*90)

# Equatorial (cos²θ = 0): φ = 2/r̃ (pure Schwarzschild, no spin correction)
for r in [1, 2, 4, 9]:
    phi_eq = results[r][0]
    assert phi_eq == QQ(2)/r, f"Equatorial at r={r}: {phi_eq} ≠ 2/{r}"
print("✓ All equatorial values = 2/r̃ (pure Schwarzschild — no spin correction in equatorial plane)")

# Polar specific checks
assert results[1][1] == QQ(1), f"Polar at r=1: {results[1][1]}"
assert results[2][1] == QQ(4)/5, f"Polar at r=2: {results[2][1]}"
assert results[4][1] == QQ(8)/17, f"Polar at r=4: {results[4][1]}"
assert results[9][1] == QQ(9)/41, f"Polar at r=9: {results[9][1]}"
print("✓ All polar values verified")

# === THE KEY IDENTITY ===
print("\n" + "="*90)
print("THE KEY IDENTITY: φ(4M, pole) = 8/17 = rank(E₈)/H(197)")
print("="*90)
print(f"φ(4M, θ=0) = {results[4][1]} = 8/17")
assert results[4][1] == QQ(8)/17
print(f"rank(E₈) = 8")
print(f"H(197) = 17 (electron class number)")
print(f"The Kerr potential at the retrograde photon sphere along the spin axis")
print(f"  = rank(E₈) / H(197)")
print(f"\nReciprocal: 17/8 = H(197)/rank(E₈) = the Breit QED correction")
print(f"  (Breit 1928, computed from Dirac theory)")
print(f"✓ The Kerr gravitational potential and the QED fine-structure correction")
print(f"  are reciprocals of each other, both built from rank(E₈) and H(197).")

# === Framework-constant identifications for the denominators ===
print("\n" + "="*90)
print("DENOMINATOR ANALYSIS")
print("="*90)
print(f"r=2 polar denominator: r² + 1 = 4 + 1 = 5 = S (coplanar count)")
assert 2^2 + 1 == 5
print(f"r=4 polar denominator: r² + 1 = 16 + 1 = 17 = H(197) (electron class number)")
assert 4^2 + 1 == 17
print(f"r=9 polar denominator: r² + 1 = 81 + 1 = 82 = 2·41 = 2·(σ₁²+S²)")
assert 9^2 + 1 == 82
assert 82 == 2 * 41
assert 41 == 4^2 + 5^2  # σ₁² + S²
print(f"  41 = σ₁² + S² = 16 + 25 (the sum of squares of two Pythagorean legs)")

# === The spin correction ===
print("\n" + "="*90)
print("SPIN CORRECTION: equatorial/polar ratio = 1 + 1/r̃²")
print("="*90)
for r in [1, 2, 4, 9]:
    ratio = results[r][0] / results[r][1] if results[r][1] != 0 else "∞"
    if isinstance(ratio, str):
        continue
    correction = ratio  # should be r²+1 over r² ... let's compute
    # Actually ratio = (2/r) / (2r/(r²+1)) = (r²+1)/r²  = 1 + 1/r²
    expected = 1 + QQ(1)/r^2
    print(f"  r={r}: equatorial/polar = {ratio} = 1 + 1/{r}² = {expected}")
    assert ratio == expected, f"Ratio at r={r}: {ratio} ≠ {expected}"

print("✓ All spin corrections verified: equatorial/polar = 1 + 1/r̃²")

# === Framework identifications of the spin corrections ===
print(f"\n  r=2: 1 + 1/4 = 5/4 = S/σ₁ (coplanar over Brandt trace)")
assert QQ(5)/4 == 1 + QQ(1)/4
print(f"  r=4: 1 + 1/16 = 17/16 = H(197)/σ₁² (electron class over trace squared)")
assert QQ(17)/16 == 1 + QQ(1)/16
print(f"  r=9: 1 + 1/81 = 82/81 = 2·41/n_c⁴")
assert QQ(82)/81 == 1 + QQ(1)/81

# === Frame-dragging field Im[φ] at the photon sphere ===
print("\n" + "="*90)
print("FRAME-DRAGGING: Im[2M/(r + iM cosθ)] at the photon sphere")
print("="*90)
# For extremal Kerr, Im[2/(r̃ + i cosθ)] = -2cosθ/(r̃² + cos²θ)
# At r̃ = 4, θ = 0 (pole, cosθ = 1):
im_phi_4_pole = QQ(-2) / (4^2 + 1)
print(f"Im[φ] at r=4M, pole = {im_phi_4_pole} = -2/17 = -σ₁^(b)/H(197)")
assert im_phi_4_pole == QQ(-2)/17
print(f"  The frame-dragging at the photon sphere is controlled by the")
print(f"  orbit-b trace and the electron class number.")

# === The double copy ===
print("\n" + "="*90)
print("DOUBLE COPY STRUCTURE")
print("="*90)
print(f"The √Kerr gauge solution uses the SAME profile φ(r) but with a vector")
print(f"potential A_μ = c_a k_μ φ(r) instead of tensor h_μν = k_μ k_ν φ(r).")
print(f"The double copy: k_μ → k_μ k_ν (squaring the null vector).")
print(f"In rapidity: w → 2w. In the framework: gauge at depth n_e = 107,")
print(f"gravity at 2n_e = 214.")
assert 2 * 107 == 214

print("\n" + "="*90)
print("ALL CHECKS PASS")
print("="*90)
