"""
The golden spiral as prime selector — does p=167 uniquely hit PDG masses?
And: the cascade primes {23, 67, 107, 167} on the spiral.
2026-06-25
"""

import math
import cmath
from sage.all import *

phi_f = (1 + math.sqrt(5)) / 2
ln_phi = math.log(phi_f)
m_e = 0.51099895

pdg_all = [('u', 2.16), ('d', 4.67), ('s', 93.4), ('c', 1275.0),
           ('b', 4180.0), ('t', 172570.0), ('p', 938.3), ('n', 939.6),
           ('π', 139.6), ('K', 493.7), ('Λ', 1115.7), ('Σ', 1189.4),
           ('Σ*', 1385), ('Ξ', 1314.9), ('Ω⁻', 1672)]

miller_angles = [30, 150, 270]
I15 = matrix.identity(QQ, 15)

# ═══════════════════════════════════════════════════════════════════════
print("=" * 80)
print("§1. PRIME SELECTION: spiral at p=167 vs p=173 vs p=181")
print("    (the three genus-14 candidates)")
print("=" * 80)

for p in [167, 173, 181]:
    r0 = 1.0 / math.sqrt(p)

    # Build transition ΔL at this prime (if BrandtModule exists)
    try:
        Bmod_p = BrandtModule(p)
        B2_p = Bmod_p.hecke_matrix(2)
        B3_p = Bmod_p.hecke_matrix(3)
        H_p = B2_p.nrows()
        I_p = matrix.identity(QQ, H_p)
        DL_p = ((3+1)*I_p - B3_p) - ((2+1)*I_p - B2_p)
        eigs_p = sorted([float(e) for e in DL_p.eigenvalues()], reverse=True)
        has_eigs = True
    except:
        has_eigs = False

    # Score: how many PDG masses does the spiral hit within 3%?
    hits = []
    for angle in miller_angles:
        for k in range(0, 30):
            theta_total = angle + 360.0 * k
            r = r0 * phi_f ** (theta_total / 360.0)
            mass_geom = r * m_e  # geometric radius × m_e

            for qn, qm in pdg_all:
                dev = abs(mass_geom - qm) / qm * 100
                if dev < 3:
                    hits.append((dev, qn, qm, angle, k, mass_geom))

    # Also check partition function on spiral if available
    pf_hits = []
    if has_eigs:
        for theta_deg in range(0, 3600, 10):
            theta_rad = theta_deg * math.pi / 180
            r = r0 * phi_f ** (theta_deg / 360.0)
            t = r * cmath.exp(1j * theta_rad)
            Z = sum(cmath.exp(-t * mu) for mu in eigs_p)
            mass_pf = abs(Z) * m_e

            for qn, qm in pdg_all:
                dev = abs(mass_pf - qm) / qm * 100
                if dev < 3:
                    pf_hits.append((dev, qn, qm, theta_deg, mass_pf))

    print(f"\n  p = {p} (r₀ = 1/√{p} = {r0:.6f}, H = {H_p if has_eigs else '?'}):")
    print(f"    Geometric hits (r×m_e within 3% of PDG): {len(hits)}")
    if hits:
        hits.sort()
        seen = set()
        for dev, qn, qm, angle, k, mass in hits[:10]:
            if qn not in seen:
                seen.add(qn)
                print(f"      {qn}: turn {k}, plane {angle}°, mass={mass:.1f} MeV ({dev:.1f}%)")

    if has_eigs:
        print(f"    Partition function hits (|Z|×m_e within 3%): {len(pf_hits)}")
        if pf_hits:
            pf_hits.sort()
            seen2 = set()
            for dev, qn, qm, theta, mass in pf_hits[:10]:
                if qn not in seen2:
                    seen2.add(qn)
                    print(f"      {qn}: θ={theta}°, mass={mass:.1f} MeV ({dev:.1f}%)")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§2. THE CASCADE PRIMES ON THE SPIRAL")
print("    {23, 67, 107, 167} — where do they sit?")
print("=" * 80)

# The cascade primes define their own AL fixed points
# At p=167, r₀ = 1/√167
# The cascade primes should appear as specific radii or turns on the 167 spiral

r0_167 = 1.0 / math.sqrt(167)

print(f"\n  Cascade primes as radii on the p=167 spiral:")
print(f"  r₀(167) = {r0_167:.6f}")

for p_c in [23, 67, 107, 167]:
    r_c = 1.0 / math.sqrt(p_c)
    # At what turn does the 167-spiral reach this radius?
    # r₀(167) · φ^(θ/360) = 1/√p_c
    # φ^(θ/360) = r_c / r₀(167) = √167/√p_c = √(167/p_c)
    ratio = r_c / r0_167
    theta_turn = 360 * math.log(ratio) / ln_phi
    turn_number = theta_turn / 360

    # The cascade step sizes
    H_c = BrandtModule(p_c).hecke_matrix(2).nrows()

    print(f"\n  p = {p_c} (H = {H_c}):")
    print(f"    r₀(p) = 1/√{p_c} = {r_c:.6f}")
    print(f"    ratio r₀({p_c})/r₀(167) = √(167/{p_c}) = {ratio:.6f}")
    print(f"    θ on 167-spiral = {theta_turn:.1f}° = {turn_number:.3f} turns")

# The cascade as a NESTED set of spirals
print(f"\n  The cascade IS nested spirals:")
print(f"    Each cascade prime p defines its own spiral with r₀ = 1/√p")
print(f"    The vacuum spiral (p=167) contains the others")

for p_c in [23, 67, 107]:
    r_ratio = math.sqrt(167.0 / p_c)
    theta = 360 * math.log(r_ratio) / ln_phi
    print(f"    p={p_c}: √(167/{p_c}) = {r_ratio:.4f}, "
          f"offset = {theta:.1f}° = {theta/120:.2f} Miller crossings")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§3. CASCADE PRIME RATIOS AS SPIRAL TURNS")
print("=" * 80)

# The ratios between consecutive cascade primes
cascade = [23, 67, 107, 167]
print(f"\n  Consecutive cascade prime ratios:")
for i in range(len(cascade)-1):
    p1, p2 = cascade[i], cascade[i+1]
    ratio = float(p2) / float(p1)
    phi_power = math.log(ratio) / ln_phi
    sqrt_ratio = math.sqrt(float(p2) / float(p1))
    theta = 360 * math.log(sqrt_ratio) / ln_phi
    print(f"    {p1}→{p2}: p₂/p₁ = {ratio:.4f}, "
          f"log_φ(p₂/p₁) = {phi_power:.4f}, "
          f"√(p₂/p₁) = {sqrt_ratio:.4f}, "
          f"spiral offset = {theta:.1f}°")

# Cumulative from the seed
print(f"\n  Cumulative from seed p=23:")
for p_c in cascade:
    ratio = float(p_c) / float(23)
    phi_power = math.log(ratio) / ln_phi
    print(f"    p={p_c}: p/23 = {ratio:.4f}, log_φ(p/23) = {phi_power:.4f}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§4. THE FULL CASCADE SPIRAL — all four primes as one structure")
print("=" * 80)

# The cascade steps are +3, +4, +5 (the Pythagorean triple)
# In spiral language: each step is a specific number of golden turns

for i in range(len(cascade)-1):
    p1, p2 = cascade[i], cascade[i+1]
    step = p2 - p1
    H1 = BrandtModule(p1).hecke_matrix(2).nrows()
    H2 = BrandtModule(p2).hecke_matrix(2).nrows()
    dim_step = H2 - H1

    # The spiral angle between p1 and p2 AL fixed points
    theta = 360 * math.log(math.sqrt(float(p2)/float(p1))) / ln_phi

    print(f"\n  {p1}→{p2}: Δp = {step}, ΔH = {dim_step}")
    print(f"    spiral angle between AL fixed points: {theta:.1f}°")
    print(f"    = {theta/120:.2f} Miller crossings")
    print(f"    = {theta/360:.3f} full turns")

# Total cascade span
theta_total = 360 * math.log(math.sqrt(167.0/23)) / ln_phi
print(f"\n  Total cascade span (23→167): {theta_total:.1f}° = {theta_total/360:.2f} turns")
print(f"  = {theta_total/120:.2f} Miller crossings")

# Is the total span a framework integer times something?
print(f"  total/120° = {theta_total/120:.4f}")
print(f"  total/360° = {theta_total/360:.4f}")

print("\nDONE")
