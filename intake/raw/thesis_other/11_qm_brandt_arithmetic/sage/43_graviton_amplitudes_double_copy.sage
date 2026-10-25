# =============================================================================
# 43_graviton_amplitudes_double_copy.sage
# P1 (graviton S-matrix): the perturbative graviton vertices as the double copy of
# the walk-count Feynman rules.  The closed non-backtracking walk counts N_m ARE the
# gauge Feynman rules (Ch13 13.1.31): N_B2=20 (kinetic), N_B3=18 (cubic vertex),
# N_B4=38 (plaquette), N_B6=144 (cavity).  They FACTOR as color x kinematic:
#     N_B2 = sigma_1 * S = 4 * 5,    N_B3 = n_c * Z_B = 3 * 6.
# BCJ/KLT (Q3): the graviton amplitude replaces the color factor with a SECOND
# kinematic factor (c -> n~), so the graviton vertices are kinematic^2:
#     graviton kinetic = S^2 = 25,   graviton cubic = Z_B^2 = 36 = n_c Z_A (BTV).
# and the coupling is the gauge coupling at DOUBLE golden depth (depth-doubling):
#     alpha_G = phi^-214 * (S^2 / n_c^3),  S^2 = 25 = the graviton kinetic numerator.
# SOLID: the walk counts (Ihara) + the double-copy coupling (0.06%, Q3).
# IDENTIFICATION: the color/kinematic split of each walk count.
# OPEN: the rigorous kinematic amplitude (momenta, polarizations, 4-point+).
# DATE: 2026-06-30.
# =============================================================================

from sage.all import *

M = BrandtModule(167); N = M.dimension(); B = M.hecke_matrix(2); q = 2
n_c, Z_B, Z_A, sig1, S, beta_0 = 3, 6, 12, 4, 5, 11
phi = (1 + sqrt(5)) / 2

# (1) the gauge Feynman rules = the non-backtracking walk counts N_m
def pm(m):
    p0 = identity_matrix(QQ, N); p1 = B
    if m == 0: return p0
    if m == 1: return p1
    for _ in range(2, m + 1):
        p0, p1 = p1, B * p1 - q * p0
    return p1
Nm = [ZZ(pm(m).trace()) for m in range(1, 7)]

print("=" * 76)
print(" P1: graviton vertices = double copy of the walk-count (gauge) Feynman rules")
print("=" * 76)
print("\n (1) gauge Feynman rules N_m (closed non-backtracking walk counts):")
print("     N_m (m=1..6) = %s" % Nm)
print("     N_B2 = %d = sigma_1*S = %d  (gauge kinetic) ? %s" % (Nm[1], sig1*S, Nm[1]==sig1*S))
print("     N_B3 = %d = n_c*Z_B  = %d  (cubic vertex)  ? %s" % (Nm[2], n_c*Z_B, Nm[2]==n_c*Z_B))
print("     N_B6 = %d = Z_A^2    = %d  (cavity -> alpha) ? %s" % (Nm[5], Z_A**2, Nm[5]==Z_A**2))

# (2) the double copy: color x kinematic -> kinematic^2  (replace c -> n~)
print("\n (2) BCJ double copy of the vertices (gauge color x kinematic -> graviton kinematic^2):")
print("     %-14s | %-18s | %-18s" % ("vertex", "gauge (color*kin)", "graviton (kin^2)"))
print("     " + "-" * 56)
print("     %-14s | sigma_1*S = %2d     | S^2     = %2d        %s"
      % ("kinetic (2pt)", sig1*S, S**2, "<- alpha_G numerator"))
print("     %-14s | n_c*Z_B   = %2d     | Z_B^2   = %2d        %s"
      % ("cubic (3pt)", n_c*Z_B, Z_B**2, "= n_c*Z_A = BTV UV-finite" if Z_B**2==n_c*Z_A else ""))
print("     graviton cubic Z_B^2 = %d = n_c*Z_A = %d (BTV Fradkin-Tseytlin) ? %s"
      % (Z_B**2, n_c*Z_A, Z_B**2 == n_c*Z_A))

# (3) the double-copy coupling: gravity = gauge at DOUBLE golden depth (Q3)
n_e = 107
alpha_G_pred = float(phi**(-2*n_e) * (Rational(S**2)/Rational(n_c**3)))
m_e, m_Pl = 0.51099895069e-3, 1.220890e19
alpha_G_meas = (m_e/m_Pl)**2
print("\n (3) double-copy coupling (depth-doubling n_e=%d -> 2n_e=%d):" % (n_e, 2*n_e))
print("     alpha_G = phi^-214 * (S^2/n_c^3) = phi^-214 * (%d/%d) = %.4e" % (S**2, n_c**3, alpha_G_pred))
print("     measured (m_e/m_Pl)^2 = %.4e   -> %.2f%% (Q3)" %
      (alpha_G_meas, abs(alpha_G_pred-alpha_G_meas)/alpha_G_meas*100))
print("     the graviton kinetic S^2 = 25 IS the alpha_G numerator (kinematic^2 = the coupling)")

print("\n  SOLID: walk counts (Ihara), the 0.06%% coupling (Q3).  IDENTIFICATION: the color/kinematic")
print("  split of each walk count, hence the kinematic^2 graviton vertices.  OPEN: the rigorous")
print("  kinematic graviton amplitude (momenta, polarizations, 4-point and beyond).")
print("=" * 76)
