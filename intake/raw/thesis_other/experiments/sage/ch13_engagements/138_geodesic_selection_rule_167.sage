"""
Geodesic selection rule on X₀(167).

A closed geodesic with trace t exists on X₀(N) only if the Kronecker symbol
(t²-4 | N) ≠ -1. At N = 167, the golden-ratio geodesic (trace t=3, disc D=5)
is ABSENT because (5|167) = -1 (5 is a quadratic non-residue mod 167).

The framework trace-constants partition into blocked and present:
  BLOCKED (D is QNR mod 167): t ∈ {3, 7, 8, 12, 13, 17, 167}
    = {n_c, b, rank, Z_A, N₊, H(197), p_α}
  PRESENT (D is QR mod 167):  t ∈ {4, 5, 6, 15, 23, 29, 137}
    = {σ₁, S, Z_B, H(167), H(263), H(349), α⁻¹}

Physical reading: "the vacuum IS the geometry with the fundamental golden-ratio
path blocked."

Source: thesis/chapters/ch1_vacuum_part1.md §1.3 L2206-2231.
Target: thesis_final/13_engagements_open_conclusions/chapter.md §13.1.
"""

# === The Kronecker / Legendre symbol test ===
def geodesic_exists(t, N):
    """Check if a closed geodesic with trace t can exist on X₀(N).
    Condition: Kronecker symbol (t²-4 | N) ≠ -1."""
    D = t^2 - 4
    return kronecker_symbol(D, N) != -1

N = 167

# === Test framework trace-constants ===
framework_traces = {
    3: 'n_c (color)',
    4: 'σ₁ (Brandt trace)',
    5: 'S (coplanar)',
    6: 'Z_B (interface)',
    7: 'b (frustration)',
    8: 'rank(E₈)',
    12: 'Z_A (kissing)',
    13: 'N₊ (Atkin-Lehner)',
    15: 'H(167) (class number)',
    17: 'H(197) (electron)',
    23: 'H(263) (muon)',
    29: 'H(349) (tau)',
    137: 'α⁻¹ (coupling)',
    167: 'p_α (the level itself)',
}

print("="*80)
print(f"GEODESIC SELECTION RULE ON X₀({N})")
print("="*80)
print(f"\n{'trace t':>8} {'D = t²-4':>10} {'(D|167)':>8} {'exists?':>8} {'framework ID':>25}")
print("-"*70)

blocked = []
present = []

for t in sorted(framework_traces.keys()):
    D = t^2 - 4
    ks = kronecker_symbol(D, N)
    exists = ks != -1
    status = "PRESENT" if exists else "BLOCKED"

    if exists:
        present.append((t, framework_traces[t]))
    else:
        blocked.append((t, framework_traces[t]))

    print(f"{t:>8} {D:>10} {ks:>8} {status:>8} {framework_traces[t]:>25}")

print(f"\n{'='*80}")
print(f"BLOCKED traces (geodesic ABSENT):")
for t, name in blocked:
    print(f"  t = {t:>3} = {name}")
print(f"\nPRESENT traces (geodesic EXISTS):")
for t, name in present:
    print(f"  t = {t:>3} = {name}")

# === Verify the golden-ratio geodesic is blocked ===
print(f"\n{'='*80}")
print(f"THE GOLDEN-RATIO GEODESIC")
print(f"{'='*80}")
D_golden = 3^2 - 4
assert D_golden == 5, f"D = {D_golden}, expected 5"
ks_golden = kronecker_symbol(5, 167)
assert ks_golden == -1, f"(5|167) = {ks_golden}, expected -1"
print(f"trace t = 3, discriminant D = t²-4 = {D_golden} = S")
print(f"Kronecker (5|167) = {ks_golden} = -1")
print(f"167 ≡ {167 % 5} (mod 5) — quadratic non-residue")
print(f"✓ The golden-ratio geodesic (the shortest closed path on X₀(1)) is ABSENT from X₀(167)")

# === Verify the congruence mechanism ===
print(f"\n{'='*80}")
print(f"WHY: 167 ≡ 2 (mod 5) makes 5 inert in Q(√5)")
print(f"{'='*80}")
assert 167 % 5 == 2
print(f"167 mod 5 = {167 % 5}")
print(f"This is the SAME congruence that:")
print(f"  - makes 167 a golden-ratio prime (orbit-a factor T²+T-1 divides charpoly)")
print(f"  - gives the Brandt charpoly its golden sector")
print(f"  - blocks the shortest modular geodesic")
print(f"All three are consequences of (5|167) = -1.")

# === The pattern: frustration blocked, matter present ===
print(f"\n{'='*80}")
print(f"THE PATTERN")
print(f"{'='*80}")
print(f"BLOCKED = frustration/structural constants: n_c, b, rank, Z_A, N₊, H(197), p_α")
print(f"PRESENT = matter-level/coupling constants:  σ₁, S, Z_B, H(167), H(263), H(349), α⁻¹")
print(f"\nThe vacuum level 167 blocks its own geodesic (t=167).")
print(f"α⁻¹ = 137 is PRESENT — its geodesic exists on X₀(167).")
print(f"\n\"The vacuum IS the geometry defined by what it REMOVES.\"")
print(f"The 7 frustrated modes (b = 7) that give α⁻¹ = 144 - 7 cannot close in 3D;")
print(f"the blocked geodesics cannot close on the modular surface.")
print(f"Both are frustration — one spatial, one spectral.")

# === Verify α⁻¹ = 137 is present ===
D_137 = 137^2 - 4
ks_137 = kronecker_symbol(D_137, 167)
assert ks_137 != -1, f"(D|167) for t=137 = {ks_137}, expected ≠ -1"
print(f"\n✓ Verified: geodesic at t = 137 = α⁻¹ EXISTS on X₀(167)")

print(f"\n{'='*80}")
print(f"ALL CHECKS PASS")
print(f"{'='*80}")
