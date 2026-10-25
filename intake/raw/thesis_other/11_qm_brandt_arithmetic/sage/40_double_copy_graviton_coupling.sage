# =============================================================================
# 40_double_copy_graviton_coupling.sage
# Q3 (quantum gravity): the perturbative graviton via the double copy.
# BCJ/KLT (Ch2 6.7): gravity = Yang-Mills x Yang-Mills -- the graviton amplitude is
# the gluon amplitude "squared" (colour -> second kinematic factor).  The framework
# reads this as DEPTH-DOUBLING: the gauge coupling lives at golden depth n_e = 107,
# gravity at 2 n_e = 214, so the gravitational fine-structure constant is
#     alpha_G = phi^(-214) * (25/27),   25/27 = S^2 / n_c^3
# (Ch12 12.1.2, the double-copy postdiction).  Compare to the measured
#     alpha_G = G m_e^2 / (hbar c) = (m_e / m_Planck)^2.
# This is the double-copy COUPLING (the tree-level handle); the rigorous discrete
# 3-point graviton S-matrix is OPEN.  DATE: 2026-06-30.
# =============================================================================

from sage.all import *

phi = (1 + sqrt(5)) / 2
n_e, S, n_c = 107, 5, 3

print("=" * 74)
print(" Q3: the double-copy gravitational coupling  (gravity = gauge^2)")
print("=" * 74)

# (1) depth-doubling = the square
print("\n (1) double copy = depth-doubling:  gauge depth n_e = %d  ->  gravity 2 n_e = %d"
      % (n_e, 2 * n_e))
print("     gravity = YM x YM  =>  the gravitational golden power is TWICE the gauge power.")

# (2) the predicted coupling alpha_G = phi^-214 * 25/27
ratio = Rational(S**2) / Rational(n_c**3)         # 25/27 = S^2 / n_c^3
alpha_G_pred = float(phi**(-2 * n_e) * ratio)
print("\n (2) alpha_G = phi^(-%d) * (25/27),  25/27 = S^2/n_c^3 = %s" % (2 * n_e, ratio))
print("     phi^(-214)        = %.6e" % float(phi**(-2 * n_e)))
print("     alpha_G (predict) = %.6e" % alpha_G_pred)

# (3) measured alpha_G = (m_e / m_Planck)^2  (CODATA)
m_e = 0.51099895069e-3        # GeV
m_Pl = 1.220890e19            # GeV (Planck mass)
alpha_G_meas = (m_e / m_Pl)**2
print("\n (3) measured alpha_G = (m_e/m_Planck)^2 = (%.6e / %.6e)^2 = %.6e"
      % (m_e, m_Pl, alpha_G_meas))

# (4) comparison
rel = abs(alpha_G_pred - alpha_G_meas) / alpha_G_meas * 100
print("\n (4) predicted / measured = %.4f   (%.2f%% from the measured value)"
      % (alpha_G_pred / alpha_G_meas, rel))
print("     log10 ratio offset in golden powers: %.3f  (phi-powers: %.2f)"
      % (log(alpha_G_pred / alpha_G_meas, 10),
         log(alpha_G_pred / alpha_G_meas) / log(phi)))

print("\n  Reading: the double-copy depth-doubling 214 = 2 n_e fixes the gravitational coupling")
print("  to within a small golden-power offset; the prefactor 25/27 = S^2/n_c^3. The classical")
print("  Kerr-Schild double copy (Monteiro-O'Connell-White) makes the substrate's Kerr cells the")
print("  squares of gauge solutions. OPEN: the rigorous discrete 3-point graviton amplitude.")
print("=" * 74)
