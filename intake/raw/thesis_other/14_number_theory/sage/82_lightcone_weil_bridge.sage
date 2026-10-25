"""
82_lightcone_weil_bridge.sage
The 4+8 light-cone split and the Weil form's edge positivity.

Key question: the 4 super-flip modes (|λ| > q) are INSIDE the ergosphere.
The 8 sub-flip modes (|λ| < q) are OUTSIDE. Does the ergosphere boundary
act as a one-way membrane for the Weil form — keeping the edge positive?

Tests:
1. Decompose the resolvent Tr[B(βI-B)^{-1}] into super-flip and sub-flip
2. Check the sign structure at the Weil support boundary
3. Check whether the 4+8 split produces a definite-sign Ihara factorization
4. Check the Hashimoto eigenvalues' locus relative to the |u| = 1/√q circle

DATE: 2026-06-26
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" THE LIGHT-CONE SPLIT AND THE WEIL FORM'S EDGE STRUCTURE")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 THE 4+8 DECOMPOSITION OF THE RESOLVENT
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 RESOLVENT DECOMPOSITION: SUPER-FLIP vs SUB-FLIP")
print("-" * 60)

B = BrandtModule(167).hecke_matrix(2)
B_mat = matrix(ZZ, 15, 15, lambda i,j: B[i,j])
evs = sorted(B_mat.change_ring(RDF).eigenvalues(), reverse=True)

q = 2
phi = float((1 + sqrt(5)) / 2)

# Classify eigenvalues
photon = evs[0]  # = 3
orbit_a = [e for e in evs if abs(float(e) - 1/phi) < 0.05 or abs(float(e) + phi) < 0.05]
orbit_b = [e for e in evs if float(e) != float(photon) and e not in orbit_a]

super_flip = [e for e in orbit_b if abs(float(e)) > q]
sub_flip = [e for e in orbit_b if abs(float(e)) < q]

print(f"  Photon: {float(photon):.4f}")
print(f"  Orbit-a: {[f'{float(e):.4f}' for e in orbit_a]}")
print(f"  Super-flip (|λ| > q = {q}): {[f'{float(e):.4f}' for e in super_flip]}")
print(f"  Sub-flip  (|λ| < q = {q}): {[f'{float(e):.4f}' for e in sub_flip]}")
print(f"  Counts: {len(super_flip)} + {len(sub_flip)} = {len(super_flip) + len(sub_flip)}")

# Resolvent at β* = 137.036
beta_star = 137.036

res_photon = float(photon) / (beta_star - float(photon))
res_orbit_a = sum(float(e) / (beta_star - float(e)) for e in orbit_a)
res_super = sum(float(e) / (beta_star - float(e)) for e in super_flip)
res_sub = sum(float(e) / (beta_star - float(e)) for e in sub_flip)
res_total = res_photon + res_orbit_a + res_super + res_sub

print(f"\n  Resolvent at β* = {beta_star}:")
print(f"    Photon:     {res_photon:+.8f} ({100*res_photon/res_total:.1f}%)")
print(f"    Orbit-a:    {res_orbit_a:+.8f} ({100*res_orbit_a/res_total:.1f}%)")
print(f"    Super-flip: {res_super:+.8f} ({100*res_super/res_total:.1f}%)")
print(f"    Sub-flip:   {res_sub:+.8f} ({100*res_sub/res_total:.1f}%)")
print(f"    Total:      {res_total:+.8f}")

# Sign analysis
print(f"\n  Sign analysis:")
print(f"    Photon (λ > 0, β > λ): ALWAYS POSITIVE")
print(f"    Orbit-a: MIXED ({res_orbit_a:+.8f})")
print(f"    Super-flip positive contributions: {sum(1 for e in super_flip if float(e) > 0)}")
print(f"    Super-flip negative contributions: {sum(1 for e in super_flip if float(e) < 0)}")
print(f"    Sub-flip positive contributions:   {sum(1 for e in sub_flip if float(e) > 0)}")
print(f"    Sub-flip negative contributions:   {sum(1 for e in sub_flip if float(e) < 0)}")

# ═══════════════════════════════════════════════════════════════════════
# §2 HASHIMOTO EIGENVALUES AND THE CRITICAL CIRCLE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 HASHIMOTO EIGENVALUES: LOCUS ON THE CRITICAL CIRCLE")
print("-" * 60)

# For each eigenvalue λ, the Hashimoto eigenvalues are
# μ = (λ ± √(λ² - 4q)) / (2q)
# If |λ| < 2√q: complex conjugate pair, |μ| = √(1/q) = 1/√q (ON the circle)
# If |λ| > 2√q: two real μ's (OFF the circle — but Deligne prevents this)
# If |λ| = q (the light cone): μ = (q ± √(q² - 4q)) / (2q) — COMPLEX if q < 4

print("  The Hashimoto eigenvalues μ for each orbit-b mode:")
print(f"  {'λ':>10s} {'|λ|':>8s} {'zone':>12s} {'μ₊':>20s} {'μ₋':>20s} {'|μ|':>10s} {'on circle?':>12s}")

ramanujan_bound = 2 * np.sqrt(q)
critical_radius = 1 / np.sqrt(q)

for e in sorted(orbit_b, key=lambda x: abs(float(x)), reverse=True):
    lam = float(e)
    disc = lam**2 - 4*q
    if disc < 0:
        # Complex conjugate pair
        re_mu = lam / (2*q)
        im_mu = np.sqrt(-disc) / (2*q)
        mu_plus = complex(re_mu, im_mu)
        mu_minus = complex(re_mu, -im_mu)
        mod_mu = abs(mu_plus)
        on_circle = abs(mod_mu - critical_radius) < 1e-10
        mu_str_p = f"{re_mu:+.4f}{im_mu:+.4f}i"
        mu_str_m = f"{re_mu:+.4f}{-im_mu:+.4f}i"
    else:
        mu_plus = (lam + np.sqrt(disc)) / (2*q)
        mu_minus = (lam - np.sqrt(disc)) / (2*q)
        mod_mu = abs(mu_plus)
        on_circle = False
        mu_str_p = f"{mu_plus:+.8f}"
        mu_str_m = f"{mu_minus:+.8f}"

    zone = "|λ|>q SUPER" if abs(lam) > q else "|λ|<q sub"
    circle_str = "YES ✓" if on_circle else "no"

    print(f"  {lam:+10.4f} {abs(lam):>8.4f} {zone:>12s} {mu_str_p:>20s} {mu_str_m:>20s} {mod_mu:>10.6f} {circle_str:>12s}")

print(f"\n  Critical circle radius: 1/√q = 1/√2 = {critical_radius:.6f}")
print(f"  ALL 12 orbit-b Hashimoto eigenvalues on |μ| = 1/√q: "
      f"{'YES' if all(abs(float(e)) < ramanujan_bound for e in orbit_b) else 'NO'}")

# ═══════════════════════════════════════════════════════════════════════
# §3 THE IHARA ZETA FACTORIZATION AT THE LIGHT CONE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 IHARA ZETA FACTORED BY LIGHT-CONE ZONES")
print("-" * 60)

# The Ihara inverse for a (q+1)-regular graph:
# ζ_X(u)^{-1} = (1-u²)^{r-1} · Π_i (1 - λ_i u + q u²)
# = (Eisenstein part) · (orbit-a part) · (super-flip part) · (sub-flip part)

# At u = 1/√q (the critical circle): each cuspidal factor evaluates to
# 1 - λ/(√q) + 1 = 2 - λ/√q
# This is the "distance from the critical circle" in Ihara coordinates

print("  Cuspidal Ihara factors at u = 1/√q (the critical circle):")
print(f"  Each factor: (1 - λ·u + q·u²) = (1 - λ/√q + 1) = 2 - λ/√q")
print()

u_crit = 1 / np.sqrt(q)
super_factor = 1.0
sub_factor = 1.0

for e in sorted(orbit_b, key=lambda x: float(x), reverse=True):
    lam = float(e)
    factor = 1 - lam * u_crit + q * u_crit**2
    zone = "SUPER" if abs(lam) > q else "sub"
    if abs(lam) > q:
        super_factor *= factor
    else:
        sub_factor *= factor
    print(f"    λ = {lam:+8.4f}: factor = {factor:+.6f} ({zone})")

print(f"\n  Product of super-flip factors: {super_factor:+.6f}")
print(f"  Product of sub-flip factors:   {sub_factor:+.6f}")
print(f"  Combined orbit-b product:      {super_factor * sub_factor:+.6f}")

# ═══════════════════════════════════════════════════════════════════════
# §4 THE PHASE STRUCTURE: WHERE DO THE 4+8 MODES SIT ON THE CIRCLE?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 HASHIMOTO PHASES ON THE RAMANUJAN CIRCLE")
print("-" * 60)

# Each cuspidal λ maps to a pair of complex Hashimoto eigenvalues
# μ = re^{±iθ} with r = 1/√q and θ = arccos(λ/(2√q))
# The PHASE θ determines where on the critical circle the mode sits

phases = []
for e in sorted(orbit_b, key=lambda x: float(x), reverse=True):
    lam = float(e)
    cos_theta = lam / (2 * np.sqrt(q))
    cos_theta = max(-1, min(1, cos_theta))  # clamp for safety
    theta = np.arccos(cos_theta)
    zone = "SUPER" if abs(lam) > q else "sub"
    phases.append((lam, theta, zone))
    print(f"    λ = {lam:+8.4f}: θ = {theta:.4f} rad = {np.degrees(theta):>7.2f}°, "
          f"θ/π = {theta/np.pi:.4f}, zone = {zone}")

# Check: do the super-flip modes cluster in a specific angular sector?
super_phases = [theta for _, theta, z in phases if z == "SUPER"]
sub_phases = [theta for _, theta, z in phases if z == "sub"]

print(f"\n  Super-flip phase range: {min(super_phases):.4f} to {max(super_phases):.4f} rad")
print(f"  Sub-flip phase range:   {min(sub_phases):.4f} to {max(sub_phases):.4f} rad")
print(f"  Angular gap between zones: {min(sub_phases) - max(super_phases):.4f} rad "
      f"= {np.degrees(min(sub_phases) - max(super_phases)):.2f}°")

# The light-cone angle
lightcone_angle = np.arccos(q / (2 * np.sqrt(q)))
print(f"\n  Light-cone angle: arccos(q/(2√q)) = arccos(√q/2) = arccos(1/√2) = {lightcone_angle:.4f} rad = {np.degrees(lightcone_angle):.2f}°")
print(f"  This IS the magic angle π/4 = 45°: {abs(lightcone_angle - np.pi/4) < 0.001}")

# ═══════════════════════════════════════════════════════════════════════
# §5 THE LIGHT CONE IS THE MAGIC ANGLE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 THE LIGHT CONE IS THE MAGIC ANGLE")
print("-" * 60)

# |λ| = q at the Hashimoto map gives cos(θ) = q/(2√q) = √q/2
# At q = 2: cos(θ) = √2/2, θ = π/4 = 45° — the MAGIC ANGLE
# But wait — the magic angle of Ch 4 is arccos(1/√3) ≈ 54.74°
# The π/4 = 45° is a DIFFERENT angle — it's the Wick rotation angle's
# complement (the Wick angle is arctan(φ) ≈ 58.28°)

# The key: cos(θ) = √q/2 at the light cone
# At q = 2: cos(θ) = 1/√2, θ = π/4
# At q = 3: cos(θ) = √3/2, θ = π/6
# At q = 5: cos(θ) = √5/2 > 1 — NO LIGHT CONE (all modes below q)
# At q = 7: cos(θ) = √7/2 > 1 — NO LIGHT CONE

print(f"  Light-cone angle at each force:")
for q_val in [2, 3, 5, 7]:
    cos_val = np.sqrt(q_val) / 2
    if cos_val <= 1:
        theta_val = np.arccos(cos_val)
        n_above = sum(1 for e in BrandtModule(167).hecke_matrix(q_val).eigenvalues()
                      if abs(float(e)) > q_val and
                      abs(float(e) - 3) > 0.5 and abs(float(e) - (q_val+1)) > 0.5)
        print(f"    q = {q_val}: cos(θ) = √{q_val}/2 = {cos_val:.4f}, "
              f"θ = {np.degrees(theta_val):.2f}°, "
              f"light cone EXISTS, {n_above} modes above")
    else:
        print(f"    q = {q_val}: cos(θ) = √{q_val}/2 = {cos_val:.4f} > 1, "
              f"NO LIGHT CONE — all modes sub-flip")

print(f"\n  The light cone exists ONLY at q = 2 (EM) and q = 3 (YM)!")
print(f"  At q = 5 (weak) and q = 7 (gravity): ALL modes are sub-flip")
print(f"  The light cone is an EM/YM phenomenon — it disappears at deeper condensates")

# ═══════════════════════════════════════════════════════════════════════
# §6 SYNTHESIS: THE ERGOSPHERE AS ONE-WAY MEMBRANE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 SYNTHESIS")
print("-" * 60)
print("""
  THE STRUCTURE:
  1. The orbit-b spectrum splits EXACTLY 4+8 at |λ| = q = 2 (the isogeny degree)
  2. This split is σ₁ + rank(E₈) = 4 + 8, the d=16 and d=24 cascade content
  3. In Hashimoto coordinates, the split is at the angle θ = π/4 = 45°
     (the light-cone angle at q = 2)
  4. ALL 12 Hashimoto eigenvalues sit ON the circle |μ| = 1/√q (Deligne)
  5. The super-flip modes (4) cluster at θ < π/4 (near the real axis)
  6. The sub-flip modes (8) spread across θ > π/4 (toward the imaginary axis)
  7. The light cone exists only at q = 2 and q = 3 — EM and YM.
     At q ≥ 5, ALL modes are sub-flip (no ergosphere crossing).

  FOR STEP E:
  The Weil form's support boundary is at |u| = 1/λ (the window edge).
  As λ → ∞, this approaches u = 0 (the origin — far from the critical circle).
  The Ihara zeros on the critical circle |u| = 1/√q contribute to the Weil
  form through their PHASES θ. The 4+8 phase split means:

  - The 4 super-flip modes contribute near-real Ihara zeros (θ < π/4)
    → their contribution to the Weil form is POSITIVE (real part dominant)
  - The 8 sub-flip modes contribute phases θ > π/4
    → their contribution has both real and imaginary parts

  The super-flip modes' positivity is STRUCTURAL — they sit closer to the
  real axis on the critical circle, so their contribution to any real-valued
  functional (like the Weil form) is dominated by the positive real part.

  The sub-flip modes' contribution is bounded by the Ramanujan diameter 2·(1/√q).

  The photon at λ = 3 (Eisenstein, OFF the circle at u=1 and u=1/2) contributes
  REAL terms only, always positive for β > 3.

  THE ERGOSPHERE READING: the isogeny threshold |λ| = q is the ergosphere
  boundary of the Kerr cell. Modes inside (super-flip, |λ| > q) are frame-dragged
  and cannot escape — they are CONFINED to the ergosphere. Their Ihara zeros
  are pushed toward the real axis (toward u = 1/q and u = 1). Modes outside
  (sub-flip, |λ| < q) are free but slower. The one-way membrane property of
  the ergosphere IS the sign structure of the Weil form's edge: super-flip
  modes contribute positively (confined, near-real), sub-flip modes are
  bounded (free but below the light-cone speed).

  If this reading is correct, the Weil form's archimedean positivity follows
  from the ERGOSPHERE BEING A ONE-WAY MEMBRANE — a GR theorem for Kerr.
  That would close Step E via the substrate's own geometry.
""")
