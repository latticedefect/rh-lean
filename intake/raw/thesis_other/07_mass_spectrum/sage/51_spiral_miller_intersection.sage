"""
The golden spiral intersecting the Miller planes.
2026-06-25

The Elser-Sloane golden spiral grows as φ per turn from the
AL fixed point i/√167. The three Miller planes sit at 120° apart
(projected along [111]). The spiral crosses each plane at specific
radii — those radii should be quark masses, and the equal spacing
should be the ~150 MeV Gell-Mann decuplet step.
"""

import math
import cmath
from sage.all import *

phi_f = (1 + math.sqrt(5)) / 2
ln_phi = math.log(phi_f)
m_e = 0.51099895
Bmod = BrandtModule(167)
I15 = matrix.identity(QQ, 15)

# The golden spiral: r(θ) = r₀ · φ^(θ/2π)
# Starting from the AL fixed point r₀ = 1/√167
r0 = 1.0 / math.sqrt(167)

# The three Miller planes project along [111] at azimuths 30°, 150°, 270°
# (equivalently 120° apart: 0°, 120°, 240° modulo orientation)
# Using the ch4 §4.1.3 projected azimuths
miller_angles = [30, 150, 270]  # degrees, from ch4

print("=" * 80)
print("§1. THE GOLDEN SPIRAL r(θ) = r₀ · φ^(θ/2π)")
print("=" * 80)

print(f"\n  r₀ = 1/√167 = {r0:.6f}")
print(f"  φ = {phi_f:.6f}")
print(f"  Growth per full turn: φ")
print(f"  Growth per 120° (one Miller plane spacing): φ^(1/3) = {phi_f**(1.0/3):.6f}")
print(f"  Growth per 60°: φ^(1/6) = {phi_f**(1.0/6):.6f}")

# ─── §2. Intersections with Miller planes ──────────────────────────────

print("\n" + "=" * 80)
print("§2. SPIRAL INTERSECTIONS WITH MILLER PLANES")
print("=" * 80)

# At each Miller plane angle θ_M, the spiral crosses at
# r = r₀ · φ^((θ_M + 360°·k) / 360°) for k = 0, 1, 2, ...

pdg = [('u', 2.16), ('d', 4.67), ('s', 93.4), ('c', 1275.0),
       ('b', 4180.0), ('t', 172570.0)]

# Also hadron masses for the Gell-Mann ladder
hadrons = [('Δ', 1232), ('Σ*', 1385), ('Ξ*', 1530), ('Ω⁻', 1672),
           ('p', 938.3), ('n', 939.6), ('Λ', 1115.7), ('Σ', 1189.4),
           ('Ξ', 1314.9), ('π', 139.6), ('K', 493.7)]

print(f"\n  Miller plane intersections (r × m_e = mass candidate):")
print(f"  {'plane':>6s}  {'θ°':>6s}  {'turn k':>7s}  {'r':>12s}  {'r×m_e MeV':>12s}  {'match':>15s}")
print("  " + "-" * 70)

all_intersections = []

for angle in miller_angles:
    for k in range(0, 30):
        theta_total = angle + 360.0 * k
        r = r0 * phi_f ** (theta_total / 360.0)
        mass = r * m_e

        match = ""
        for qn, qm in pdg + hadrons:
            dev = abs(mass - qm) / qm * 100
            if dev < 5:
                match = f"{qn} ({dev:.1f}%)"

        if match or (mass > 1 and mass < 200000):
            plane_name = f"[{'110' if angle==30 else '101' if angle==150 else '011'}]"
            all_intersections.append((mass, plane_name, angle, k, r, match))

            if match:
                print(f"  {plane_name:>6s}  {angle:6.0f}  {k:7d}  {r:12.4f}  "
                      f"{mass:12.3f}  {match:>15s}")

# ─── §3. The equal spacing test — Gell-Mann decuplet ──────────────────

print("\n" + "=" * 80)
print("§3. EQUAL SPACING FROM CONSECUTIVE MILLER-PLANE CROSSINGS")
print("=" * 80)

# The decuplet: Δ(1232) → Σ*(1385) → Ξ*(1530) → Ω⁻(1672)
# Steps: 153, 145, 142 MeV (~150 MeV each)
# Each step adds one strange quark = one Miller plane crossing

# The spiral crosses three planes per full turn.
# The mass DIFFERENCE between consecutive crossings (120° apart) is:
# Δm = r₀ · m_e · φ^(θ₁/360) · (φ^(120/360) - 1)
#     = mass_at_crossing · (φ^(1/3) - 1)

phi_third = phi_f ** (1.0/3)
print(f"\n  φ^(1/3) = {phi_third:.6f}")
print(f"  φ^(1/3) - 1 = {phi_third - 1:.6f}")
print(f"  (φ^(1/3) - 1) × Λ_QCD ≈ {(phi_third - 1) * 217:.1f} MeV")
print(f"  (φ^(1/3) - 1) × m_p ≈ {(phi_third - 1) * 938.3:.1f} MeV")

# The Gell-Mann step ~150 MeV:
# If mass_base ≈ 1232 MeV (Δ), step = 1232 × (φ^(1/3) - 1) = ?
gm_step = 1232 * (phi_third - 1)
print(f"\n  Gell-Mann step from Δ(1232): {gm_step:.1f} MeV")
print(f"  Actual steps: 153, 145, 142 MeV")
print(f"  Average: 146.7 MeV")

# Wait — the step should be ADDITIVE (constant ~150), not multiplicative
# For an additive step from the spiral, we need the DIFFERENCE in r
# between consecutive crossings at the SAME radius range

# At the baryon octet/decuplet scale (~1200 MeV), what is the step
# between consecutive Miller plane crossings?

# Solve: r₀ · φ^(θ/360) · m_e = 1232 for θ
theta_delta = 360 * math.log(1232 / (r0 * m_e)) / ln_phi
print(f"\n  θ at Δ(1232) = {theta_delta:.1f}° = {theta_delta/360:.2f} turns")

# The next three crossings
masses_at_crossings = []
for i in range(4):
    theta_i = theta_delta + i * 120  # each Miller plane 120° apart
    r_i = r0 * phi_f ** (theta_i / 360)
    mass_i = r_i * m_e
    masses_at_crossings.append(mass_i)

print(f"\n  Four consecutive Miller-plane crossings from Δ:")
for i, m in enumerate(masses_at_crossings):
    step = m - masses_at_crossings[i-1] if i > 0 else 0
    print(f"    crossing {i}: mass = {m:.1f} MeV" +
          (f"  (step = {step:.1f} MeV)" if i > 0 else ""))

print(f"\n  Decuplet observed: Δ(1232) → Σ*(1385) → Ξ*(1530) → Ω⁻(1672)")
print(f"  Steps: 153, 145, 142")

# ─── §4. The partition function ON the spiral ─────────────────────────

print("\n" + "=" * 80)
print("§4. PARTITION FUNCTION ON THE GOLDEN SPIRAL")
print("=" * 80)

# Parameterize the spiral as complex time:
# t(θ) = r(θ) · e^{iθ} = r₀ φ^(θ/2π) · e^{iθ}
# This is the golden spiral in the complex t-plane
# Evaluate Z(t(θ)) at each Miller plane crossing

eigs_23 = sorted([float(e) for e in
    (((3+1)*I15 - Bmod.hecke_matrix(3)) - ((2+1)*I15 - Bmod.hecke_matrix(2))).eigenvalues()],
    reverse=True)

eigs_57 = sorted([float(e) for e in
    (((7+1)*I15 - Bmod.hecke_matrix(7)) - ((5+1)*I15 - Bmod.hecke_matrix(5))).eigenvalues()],
    reverse=True)

def Z_c(eigs, t):
    return sum(cmath.exp(-t * mu) for mu in eigs)

print(f"\n  Z(t) on the spiral t(θ) = r₀·φ^(θ/2π)·e^(iθ) at q=2→3:")
print(f"  {'θ°':>6s}  {'r':>10s}  {'|Z|':>10s}  {'|Z|×m_e':>10s}  {'match':>15s}")
print("  " + "-" * 60)

for theta_deg in range(0, 3600, 10):
    theta_rad = theta_deg * math.pi / 180
    r = r0 * phi_f ** (theta_deg / 360.0)
    t = r * cmath.exp(1j * theta_rad)
    Z = Z_c(eigs_23, t)
    mass = abs(Z) * m_e

    match = ""
    for qn, qm in pdg + hadrons:
        dev = abs(mass - qm) / qm * 100
        if dev < 5:
            match = f"{qn} ({dev:.1f}%)"

    if match:
        on_miller = any(abs(theta_deg % 360 - a) < 15 or abs(theta_deg % 360 - a - 360) < 15
                        for a in miller_angles)
        miller_tag = " [MILLER]" if on_miller else ""
        print(f"  {theta_deg:6d}  {r:10.4f}  {abs(Z):10.4f}  {mass:10.3f}  {match:>15s}{miller_tag}")

print("\nDONE")
