# =============================================================================
# 17_ghost_angle_interplane.sage
# The ghost angle: the deviation from perfect 120° RGB separation due to
# the Z_B/S = 6/5 inter-plane coupling asymmetry.
#
# The older work found matter transmission peaks at 118° instead of 120°,
# a 2° offset. Does the M₃ eigenvector structure produce this?
#
# M₃ = [[0, Z_B, S], [Z_B, 0, S], [S, S, 0]] = [[0,6,5],[6,0,5],[5,5,0]]
# eigenvalues = {beta_0, -sigma_1, -Z_B} = {11, -4, -6}
#
# With EQUAL coupling {k,k,k}: eigenvalues = {2k, -k, -k} (degenerate)
#   eigenvectors at exactly 120° → perfect RGB symmetry
# With ASYMMETRIC coupling {6,5,5}: degeneracy BROKEN
#   eigenvectors shift → the ghost angle
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
import math

RF = RealField(100)
PI = RF(pi)

print("=" * 72)
print(" THE GHOST ANGLE: Z_B/S = 6/5 ASYMMETRY IN THE COLOR PLANES")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 THE INTER-PLANE COUPLING MATRIX M₃
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 THE COUPLING MATRIX AND ITS EIGENVECTORS")
print("-" * 60)

Z_B = 6
S = 5
n_c = 3
sigma1 = 4
beta0 = 11

# Build M₃ from the ACTUAL B₂(167) matrix with the thesis coloring
Bmod = BrandtModule(167)
B2_full = Bmod.hecke_matrix(2)

# Core vertices (0-indexed): {1,...,14} minus shed {0,11,12} (thesis 0-indexed)
core = [1,2,3,4,5,6,7,8,9,10,13,14]
Bc = matrix(ZZ, 12, 12)
for i_idx, i in enumerate(core):
    for j_idx, j in enumerate(core):
        Bc[i_idx, j_idx] = int(B2_full[i,j])

# Thesis coloring (core-indexed):
# P_R = core positions {0,3,6,9} = vertices {1,4,7,10}
# P_G = core positions {1,2,4,10} = vertices {2,3,5,13}
# P_B = core positions {5,7,8,11} = vertices {6,8,9,14}
coloring = [0]*12
for idx in [0,3,6,9]: coloring[idx] = 0   # R
for idx in [1,2,4,10]: coloring[idx] = 1  # G
for idx in [5,7,8,11]: coloring[idx] = 2  # B

# Build M₃ by summing directed edges between planes
M3 = matrix(QQ, 3, 3)
for i in range(12):
    for j in range(12):
        ci, cj = coloring[i], coloring[j]
        if ci != cj:
            M3[ci, cj] += Bc[i,j]
print("  M₃ = " + str(M3))
print("  eigenvalues: " + str(sorted(M3.eigenvalues(), reverse=True)))

# Eigenvectors
eig_data = M3.change_ring(RF).eigenvectors_right()
print("\n  Eigenvectors:")
for eigenvalue, eigenvectors, multiplicity in eig_data:
    for v in eigenvectors:
        print("    lambda = %+10.4f: v = (%s)" % (float(eigenvalue),
              ", ".join("%.4f" % float(x) for x in v)))

# ═══════════════════════════════════════════════════════════════════════
# §2 EQUAL-COUPLING COMPARISON
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 COMPARISON WITH EQUAL COUPLING")
print("-" * 60)

k_avg = QQ(Z_B + S + S) / 3  # average coupling = 16/3
print("  Average coupling: (%d + %d + %d)/3 = %s" % (Z_B, S, S, k_avg))

# Equal coupling matrix
M3_equal = matrix(QQ, [[0, k_avg, k_avg], [k_avg, 0, k_avg], [k_avg, k_avg, 0]])
print("  M₃(equal) eigenvalues: " + str(sorted(M3_equal.eigenvalues(), reverse=True)))
print("  M₃(actual) eigenvalues: " + str(sorted(M3.eigenvalues(), reverse=True)))
print("  Splitting: %d and %d instead of both %s" % (-sigma1, -Z_B, -k_avg))
print("  Splitting magnitude: |(-6) - (-4)| = 2 = sigma_1^(b)")

# ═══════════════════════════════════════════════════════════════════════
# §3 THE ANGULAR STRUCTURE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 THE ANGULAR STRUCTURE OF THE EIGENVECTORS")
print("-" * 60)

# The three planes project onto a 2D space perpendicular to [111]
# Standard projection: plane i at angle (i-1)*120° from vertical
# P_R at 0°, P_G at 120°, P_B at 240° (or equivalently -120°)

# In 2D, represent each plane as a unit vector at its azimuth
plane_angles = [0, 2*math.pi/3, 4*math.pi/3]  # R, G, B at 0°, 120°, 240°
plane_vectors = [(math.cos(a), math.sin(a)) for a in plane_angles]

print("  Miller plane azimuths: 0°, 120°, 240° (equally spaced)")

# The eigenvectors of M₃ tell us the effective angular modes
# λ = 11 (dominant): the "sum" mode, all three planes in phase
# λ = -4: one "difference" mode
# λ = -6: the other "difference" mode

# Get numerical eigenvectors
M3_RF = M3.change_ring(RF)
eig_rf = M3_RF.eigenvectors_right()

for eigenvalue, eigenvectors, mult in sorted(eig_rf, key=lambda x: -float(x[0])):
    for v in eigenvectors:
        v_norm = v / v.norm()
        print("\n  lambda = %+.4f:" % float(eigenvalue))
        print("    eigenvector = (%.6f, %.6f, %.6f)" % tuple(float(x) for x in v_norm))

        # Project onto the 2D plane using the Miller-plane directions
        proj_x = sum(float(v_norm[i]) * plane_vectors[i][0] for i in range(3))
        proj_y = sum(float(v_norm[i]) * plane_vectors[i][1] for i in range(3))
        proj_angle = math.atan2(proj_y, proj_x) * 180 / math.pi
        proj_mag = math.sqrt(proj_x**2 + proj_y**2)

        print("    2D projection: (%.6f, %.6f), angle = %.4f°, magnitude = %.6f" %
              (proj_x, proj_y, proj_angle, proj_mag))

# ═══════════════════════════════════════════════════════════════════════
# §4 THE GHOST ANGLE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 THE GHOST ANGLE")
print("-" * 60)

# The two "color" eigenvectors (λ = -4 and λ = -6) define the effective
# angular separation. With equal coupling, they'd be at exactly ±60°
# from some reference (making 120° between them). With asymmetric coupling,
# the angle shifts.

# Get the two color eigenvectors
color_vecs = []
for eigenvalue, eigenvectors, mult in sorted(eig_rf, key=lambda x: -x[0]):
    if float(eigenvalue) < -0.5:
        for v in eigenvectors:
            v_norm = v / v.norm()
            proj_x = sum(float(v_norm[i]) * plane_vectors[i][0] for i in range(3))
            proj_y = sum(float(v_norm[i]) * plane_vectors[i][1] for i in range(3))
            color_vecs.append((float(eigenvalue), proj_x, proj_y,
                             math.atan2(proj_y, proj_x)))

if len(color_vecs) == 2:
    ev1, x1, y1, a1 = color_vecs[0]
    ev2, x2, y2, a2 = color_vecs[1]
    angle_between = abs(a1 - a2) * 180 / math.pi
    if angle_between > 180:
        angle_between = 360 - angle_between

    print("  Color eigenvector 1 (λ=%+.0f): angle = %.4f°" % (ev1, a1*180/math.pi))
    print("  Color eigenvector 2 (λ=%+.0f): angle = %.4f°" % (ev2, a2*180/math.pi))
    print("  Angle between color eigenvectors = %.4f°" % angle_between)
    print("  Deviation from 120°: %.4f°" % abs(angle_between - 120))
    print()
    print("  The ghost angle = 120° - %.4f° = %.4f°" % (angle_between, 120 - angle_between))

# ═══════════════════════════════════════════════════════════════════════
# §5 THE TRANSMISSION PATTERN
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 TRANSMISSION PATTERN FROM R PLANE")
print("-" * 60)

# The transmission amplitude from R to a direction θ is proportional to
# how much that direction couples to R's neighbors G and B.
# T(θ) = Z_B * cos(θ - 120°) + S * cos(θ - 240°)  (simplified)

print("  Transmission amplitude from R as a function of angle θ:")
print("  T(θ) = Z_B·f(θ, 120°) + S·f(θ, 240°)")
print()

# More precisely: the Green's function from R at angle 0 to direction θ
# involves the eigenvector projections at angle θ.
# The M₃ propagator is G(ω) = (ωI - M₃)^(-1)
# The R→θ element is the projection of G onto the θ direction

# Simple model: transition amplitude from R to direction θ
# A(θ) = Σ_λ (v_λ · e_R)(v_λ · e_θ) / (ω - λ)
# where e_R = (1,0,0) and e_θ is projected onto the plane basis

# At the saddle point (resonance), the peak angle gives the ghost angle
best_angle = 0
best_amp = 0

for theta_deg in range(0, 360):
    theta = theta_deg * math.pi / 180
    # Amplitude = coupling to G at 120° + coupling to B at 240°
    amp = Z_B * math.cos(theta - 2*math.pi/3)**2 + S * math.cos(theta - 4*math.pi/3)**2
    if amp > best_amp and theta_deg > 90 and theta_deg < 150:
        best_amp = amp
        best_angle = theta_deg

print("  Peak transmission angle (near 120°): %d°" % best_angle)
print("  Ghost angle offset from 120°: %d°" % abs(best_angle - 120))
print()

# More precise scan
best_angle_fine = 100.0
best_amp_fine = 0
for theta_100 in range(10000, 15000):
    theta = theta_100 / 100.0 * math.pi / 180
    amp = Z_B * math.cos(theta - 2*math.pi/3)**2 + S * math.cos(theta - 4*math.pi/3)**2
    if amp > best_amp_fine:
        best_amp_fine = amp
        best_angle_fine = theta_100 / 100.0

print("  Fine scan peak: %.2f°" % best_angle_fine)
print("  Offset from 120°: %.2f°" % abs(best_angle_fine - 120))

# ═══════════════════════════════════════════════════════════════════════
# §6 THE COUPLING RATIO AND THE ANGULAR OFFSET
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 THE COUPLING RATIO Z_B/S = 6/5")
print("-" * 60)

ratio = QQ(Z_B) / QQ(S)
print("  Z_B/S = %s = %.6f" % (ratio, float(ratio)))
print("  1 - S/Z_B = 1 - 5/6 = 1/6 = 1/Z_B")
print("  Z_B - S = 1 (the Kerr shadow ratio minus unity)")
print()

# The angular deviation should be related to (Z_B - S)/(Z_B + S)
deviation_frac = QQ(Z_B - S) / QQ(Z_B + S)
deviation_deg = float(deviation_frac) * 120
print("  (Z_B - S)/(Z_B + S) = %s = %.6f" % (deviation_frac, float(deviation_frac)))
print("  × 120° = %.4f°" % deviation_deg)
print()

# Or (Z_B - S)/Z_A = 1/12
print("  (Z_B - S)/Z_A = 1/12 = 1/Z_A")
print("  × 120° = %.4f°" % (120.0/12))
print("  10° — not 2°")
print()

# arctan((Z_B-S)/Z_A)?
atan_val = math.atan(1.0/12) * 180 / math.pi
print("  arctan(1/Z_A) = arctan(1/12) = %.4f°" % atan_val)
print()

# The 2° offset: is it arctan(1/n_e)?
print("  arctan(1/n_c) = %.4f°" % (math.atan(1.0/3) * 180/math.pi))
print("  arctan(1/sigma1) = %.4f°" % (math.atan(1.0/4) * 180/math.pi))
print("  arctan(1/S) = %.4f°" % (math.atan(1.0/5) * 180/math.pi))
print("  arctan(1/Z_B) = %.4f°" % (math.atan(1.0/6) * 180/math.pi))
print("  arctan(1/b) = %.4f°" % (math.atan(1.0/7) * 180/math.pi))
print("  arctan(1/Z_A) = %.4f°" % (math.atan(1.0/12) * 180/math.pi))
print("  arctan(1/30) = %.4f° (h(E8))" % (math.atan(1.0/30) * 180/math.pi))
print()

# The exact ghost angle from the eigenvalue structure:
# The splitting is |-6 - (-4)| = 2 = sigma_1^(b)
# The average is (-6 + -4)/2 = -5 = -S
# The relative splitting = 2/(2*5) = 1/S = 0.2
# Angular splitting = (1/S) × 120°/2 = (1/5) × 60° = 12°
# But that's per side, so effective angle = 120° - 2×? or 120° ± 12°?

print("  Eigenvalue splitting: sigma_1^(b) = 2")
print("  Relative splitting: 2/(2*S) = 1/S = 0.2")
print("  Angular equivalent: 120° * (1 - S/(S+1)) = 120° * 1/6 = 20°")
print("  Or: 120° * sigma_1^(b)/(beta_0 + sigma_1 + Z_B) = 120° * 2/21 = %.4f°" %
      (120.0 * 2/21))

# Actually: the eigenvector rotation from the symmetric case
# Symmetric M₃ has eigenvectors (1,1,1), (1,ω,ω²), (1,ω²,ω) where ω = e^(2πi/3)
# Asymmetric M₃ rotates these. The rotation angle IS the ghost angle.

# Let me compute it directly from the eigenvectors
print("\n  Direct eigenvector computation:")

# Get exact rational eigenvectors
for eigenvalue, eigenvectors, mult in sorted(M3.change_ring(RF).eigenvectors_right(), key=lambda x: -float(x[0])):
    for v in eigenvectors:
        print("    lambda = %+.4f: (%.4f, %.4f, %.4f)" % (float(eigenvalue),
              float(v[0]), float(v[1]), float(v[2])))
        if float(eigenvalue) < -3.5 and float(eigenvalue) > -5.5:
            v_m4 = [float(x) for x in v]
        if float(eigenvalue) < -5.5:
            v_m6 = [float(x) for x in v]

# The symmetric eigenvectors would be (1, ω, ω²) and (1, ω², ω)
# In real form: (1, -1/2, -1/2) and (0, √3/2, -√3/2)
# = (1, cos(120°), cos(240°)) and (0, sin(120°), sin(240°))

sym1 = [1, -0.5, -0.5]  # real part of (1, ω, ω²)
sym2 = [0, math.sqrt(3)/2, -math.sqrt(3)/2]  # imaginary part

# Normalize
norm_s1 = math.sqrt(sum(x**2 for x in sym1))
norm_s2 = math.sqrt(sum(x**2 for x in sym2))
sym1 = [x/norm_s1 for x in sym1]
sym2 = [x/norm_s2 for x in sym2]

# The actual eigenvectors vs symmetric ones
# The angle between actual and symmetric measures the ghost rotation
dot_m4_s1 = sum(a*b for a,b in zip(v_m4, sym1)) / math.sqrt(sum(x**2 for x in v_m4))
dot_m4_s2 = sum(a*b for a,b in zip(v_m4, sym2)) / math.sqrt(sum(x**2 for x in v_m4))
ghost_angle_rad = math.atan2(dot_m4_s2, dot_m4_s1)
ghost_angle_deg = ghost_angle_rad * 180 / math.pi

print("\n  Ghost angle (rotation of λ=-4 eigenvector from symmetric):")
print("    cos(ghost) = %.6f" % dot_m4_s1)
print("    sin(ghost) = %.6f" % dot_m4_s2)
print("    ghost angle = %.4f°" % ghost_angle_deg)
print()
print("    The 120° effective separation becomes: 120° + 2×%.4f° = %.4f°" %
      (ghost_angle_deg, 120 + 2*ghost_angle_deg))
print("    Or: 120° - 2×%.4f° = %.4f°" %
      (abs(ghost_angle_deg), 120 - 2*abs(ghost_angle_deg)))

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
