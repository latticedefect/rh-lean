# =============================================================================
# 07_hashimoto_phase_hierarchy.sage
# The irrational hierarchy: which irrationals emerge at each Hecke level
#
# For each force q ∈ {2,3,5,7}, the orbit-a Hashimoto eigenvalue
# mu = (-Tr ± i*sqrt(|Delta|)) / 2 sits on the Ramanujan circle |mu| = sqrt(q).
# Its phase theta_q = arccos(-Tr/(2*sqrt(q))) has:
#   cos^2(theta) = Tr^2/(4q)  — a framework coupling constant
#   sin^2(theta) = |Delta|/(4q) — the Hashimoto discriminant fraction
#   Im(mu) = sqrt(|Delta|)/2    — a force-specific irrational
#
# KEY FINDINGS:
#   cos^2(theta_YM) = 1/12 = 1/Z_A = the Connes coupling xi_0
#   cos^2(theta_EM) = 1/8 = 1/rank(E8)
#   theta_weak = arccos(1/sqrt(5)) = the Kerr extremality angle
#   Each force surfaces sqrt(framework constant) as its characteristic irrational
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

print("=" * 72)
print(" HASHIMOTO PHASE HIERARCHY ACROSS THE FOUR FORCES")
print("=" * 72)

# Build all four Hecke operators
p = 167
M = BrandtModule(p)
H = 15

# Golden eigenform Hecke traces at each force
# From the B_q computations: Tr(a_q) = {-1, -1, -2, -5}
forces = [
    (2, -1, "EM"),
    (3, -1, "YM/strong"),
    (5, -2, "weak"),
    (7, -5, "gravity"),
]

# ═══════════════════════════════════════════════════════════════════════
# §1  THE COS^2 / SIN^2 TABLE (exact rationals)
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 THE PHASE TABLE (exact)")
print("-" * 72)

print(f"\n  {'q':>4s}  {'force':>10s}  {'Tr':>4s}  {'cos^2':>12s}  {'sin^2':>12s}  {'|Delta|':>8s}  {'Im(mu)':>12s}")
print("  " + "-" * 72)

for q, tr, force in forces:
    cos2 = QQ(tr^2) / QQ(4*q)
    delta = tr^2 - 4*q
    abs_delta = abs(delta)
    sin2 = QQ(abs_delta) / QQ(4*q)

    # Im(mu)
    if abs_delta.is_square():
        im_str = "%d (rational)" % isqrt(abs_delta)
    else:
        im_str = "sqrt(%d)" % abs_delta

    print(f"  {q:4d}  {force:>10s}  {tr:4d}  {str(cos2):>12s}  {str(sin2):>12s}  {abs_delta:8d}  {im_str:>12s}")

# ═══════════════════════════════════════════════════════════════════════
# §2  FRAMEWORK IDENTIFICATIONS
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 FRAMEWORK IDENTIFICATIONS")
print("-" * 72)

ids = [
    (2, "1/8 = 1/rank(E8)", "7/8 = b/rank(E8)", "sqrt(7) = sqrt(b)"),
    (3, "1/12 = 1/Z_A = CONNES xi_0", "11/12 = beta_0/Z_A", "sqrt(11) = sqrt(beta_0)"),
    (5, "1/5 = 1/S", "4/5 = sigma_1/S", "4 = sigma_1 [RATIONAL]"),
    (7, "25/28 = S^2/dim(SO8)", "3/28 = n_c/(sigma_1*b)", "sqrt(3) = sqrt(n_c)"),
]

for q, cos2_id, sin2_id, im_id in ids:
    force = [f for qq, _, f in forces if qq == q][0]
    print(f"\n  q={q} ({force}):")
    print(f"    cos^2 = {cos2_id}")
    print(f"    sin^2 = {sin2_id}")
    print(f"    Im(mu)/2 = {im_id}")

# ═══════════════════════════════════════════════════════════════════════
# §3  ORBIT-A PHASE ANGLES (numerical)
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 ORBIT-A PHASE ANGLES")
print("-" * 72)

RF = RealField(200)
PI = RF(pi)

phases = {}
for q, tr, force in forces:
    cos_th = RF(-tr) / (2 * RF(q).sqrt())
    th = cos_th.arccos()
    phases[q] = th
    print(f"  q={q} ({force:>10s}): theta = {float(th):.10f} rad = {float(th/PI):.10f} * pi = {float(th*180/PI):.4f} deg")

# ═══════════════════════════════════════════════════════════════════════
# §4  PHASE SUM → 5pi/4?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 PHASE SUM")
print("-" * 72)

total = sum(phases.values())
target = 5 * PI / 4
deficit = total - target

print(f"  Sum of four orbit-a phases = {float(total):.10f} rad")
print(f"  5*pi/4                     = {float(target):.10f} rad")
print(f"  Deficit                    = {float(deficit):.6e} rad")
print(f"  Relative                   = {float(deficit/target):.6e}")
print(f"  Deficit/pi                 = {float(deficit/PI):.10f}")
print(f"  Status: {'NEAR-MISS (0.03%)' if abs(float(deficit/target)) < 0.001 else 'NOT CLOSE'}")

# ═══════════════════════════════════════════════════════════════════════
# §5  THE WEAK PHASE = KERR EXTREMALITY ANGLE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 WEAK PHASE = KERR EXTREMALITY")
print("-" * 72)

th_weak = phases[5]
extremality = RF(1) / RF(5).sqrt()  # r+/a = 1/sqrt(5) at d=8
th_extremality = extremality.arccos()
arctan2 = RF(2).arctan()

print(f"  theta(weak)       = {float(th_weak):.10f} rad = {float(th_weak*180/PI):.6f} deg")
print(f"  arccos(1/sqrt(5)) = {float(th_extremality):.10f} rad")
print(f"  arctan(2)         = {float(arctan2):.10f} rad")
print(f"  Match: {abs(float(th_weak - th_extremality)) < 1e-15}")
print(f"  theta(weak) IS the extremality angle of the d=8 Kerr cell")

# ═══════════════════════════════════════════════════════════════════════
# §6  FULL 14-EIGENVALUE PHASE BUDGET AT q=2
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 FULL CUSPIDAL PHASE BUDGET AT q=2")
print("-" * 72)

B2 = M.hecke_matrix(2)
eigs_raw = B2.eigenvalues()
eigs = sorted([RF(e) for e in eigs_raw], reverse=True)

cusp_phases = []
for lam in eigs:
    if abs(float(lam) - 3.0) > 0.01:
        cos_th = lam / (2 * RF(2).sqrt())
        if abs(float(cos_th)) <= 1.0001:
            cos_th = max(RF(-1), min(RF(1), cos_th))
            th = cos_th.arccos()
            cusp_phases.append((float(lam), float(th)))

phase_sum = sum(th for _, th in cusp_phases)
n_cusp = len(cusp_phases)

print(f"  {n_cusp} cuspidal eigenvalues on circle |mu| = sqrt(2)")
print(f"  Phase sum = {phase_sum:.10f} rad = {phase_sum/float(PI):.10f} * pi")
print(f"  7*pi      = {7*float(PI):.10f} rad")
deficit_7pi = 7*float(PI) - phase_sum
print(f"  7*pi - sum = {deficit_7pi:.10f} rad = {deficit_7pi/float(PI):.10f} * pi")
print(f"  pi/7       = {float(PI)/7:.10f} rad")
print(f"  Match to pi/b: {abs(deficit_7pi - float(PI)/7):.6e} ({abs(deficit_7pi - float(PI)/7)/(float(PI)/7)*100:.3f}%)")

# ═══════════════════════════════════════════════════════════════════════
# §7  SATO-TATE: WHERE PI ENTERS THROUGH THE DENSITY
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§7 SATO-TATE DISTRIBUTION ACROSS THE LEVEL TOWER")
print("-" * 72)
print("  As p -> infinity, the cuspidal eigenvalue phases theta_p = arccos(a_p/(2*sqrt(p)))")
print("  become equidistributed with measure (2/pi)*sin^2(theta) d(theta).")
print("  The factor 2/pi IS pi appearing as the angular capacity of the Ramanujan circle.")
print("  pi enters the framework through the CONTINUUM LIMIT of the eigenvalue statistics.")

# Compute the phase distribution for p = 167 and compare to Sato-Tate
print(f"\n  At p = 167:")
n_bins = 10
bins = [0] * n_bins
for lam_f, th in cusp_phases:
    b_idx = min(int(th / float(PI) * n_bins), n_bins - 1)
    bins[b_idx] += 1

print(f"  Phase distribution (14 cuspidal, 10 bins of pi/10):")
for i in range(n_bins):
    th_mid = (i + 0.5) * float(PI) / n_bins
    st_expected = 14 * (2 / float(PI)) * (float(sin(th_mid)))**2 * float(PI) / n_bins
    bar = "#" * bins[i]
    print(f"    [{i*18:3d}-{(i+1)*18:3d}] deg: {bins[i]:2d} {bar:14s}  (Sato-Tate: {st_expected:.1f})")

print("\n  14 eigenvalues is too few for a clean Sato-Tate test.")
print("  The real test requires summing across 100+ primes in the tower.")

# ═══════════════════════════════════════════════════════════════════════
# §8  SUMMARY: THE IRRATIONAL HIERARCHY
# ═══════════════════════════════════════════════════════════════════════
print("\n\n" + "=" * 72)
print(" SUMMARY: THE IRRATIONAL HIERARCHY")
print("=" * 72)
print("""
  Level 1 — sqrt(2): the isogeny degree q=2, the Ramanujan circle radius,
            the quantum amplitude 1/sqrt(q). DEFINED BY the 2-isogeny flip.

  Level 2 — phi (sqrt(5)): the orbit-a eigenvalue of B_2(167), the golden
            extremality r+/a = 1/sqrt(5). DEFINED BY the Brandt spectrum.
            Collapses at q=5 (ramification), persists at q=2,3, shifts at q=7.

  Level 3 — pi: the angular capacity of the Ramanujan circle, the Sato-Tate
            normalisation 2*sin^2(theta)/pi, the continuum limit of the walk
            counts. DEFINED BY the graph's spectral statistics in the tower limit.

  Level 4 — e: the Boltzmann/Bose-Einstein base, n_i = 1/(e^(eps_i) - 1),
            the thermal reading of the primon gas. DEFINED BY the statistics
            of the flip-mode occupation numbers.

  Each irrational lives at a different structural level:
    sqrt(2) = the flip (discrete)
    phi     = the spectrum (algebraic)
    pi      = the geometry (angular, continuum limit)
    e       = the thermodynamics (statistical)
""")

print("=" * 72)
print(" DONE")
print("=" * 72)
