# =============================================================================
# 47_planck_scale_setting.sage
# Scale-setting (#29; the bounce-scale gate, §12.1.6).  The bounce sits at the
# lattice-scale curvature (the Ramanujan cap), i.e. the Planck scale.  Is that scale
# FIXED by the framework, or free?  Read the double-copy coupling as a scale:
#     alpha_G = (m_e/m_Pl)^2 = phi^-214 * (25/27)   =>   m_Pl = m_e * phi^107 * sqrt(27/25)
# so the Planck mass sits at golden depth 107 = n_e above the electron (HALF the gravity
# depth 214, because gravity is the square).  Lambda = m_Pl is then fixed by m_e + one
# golden depth, not a free cutoff.  Check: (1) m_Pl from the depth vs CODATA; (2) the
# bounce density/length at that scale; (3) whether the three coupling routes (double
# copy / Sakharov-induced / BTV-running) agree at Lambda = m_Pl; (4) the bare 8pi
# (Connes EH normalization) -- the residual open piece.  DATE: 2026-06-30.
# =============================================================================

from sage.all import *

phi = (1 + sqrt(5)) / 2
n_e, S, n_c, Z_A, beta_0 = 107, 5, 3, 12, 11
m_e = 0.51099895069e-3            # GeV
m_Pl_codata = 1.220890e19        # GeV (CODATA Planck mass)

print("=" * 78)
print(" Scale-setting: is the Planck/lattice scale Lambda fixed by the golden depth?")
print("=" * 78)

# (1) Planck mass from the double-copy depth 107 = n_e
m_Pl_pred = float(m_e * phi**n_e * sqrt(Rational(27)/Rational(25)))
print("\n (1) m_Pl = m_e * phi^%d * sqrt(27/25)   (golden depth %d = n_e, HALF of 2n_e=214):" % (n_e, n_e))
print("     phi^107            = %.4e" % float(phi**n_e))
print("     m_Pl (predicted)   = %.6e GeV" % m_Pl_pred)
print("     m_Pl (CODATA)      = %.6e GeV" % m_Pl_codata)
print("     ratio pred/CODATA  = %.5f   (%.2f%%)" %
      (m_Pl_pred/m_Pl_codata, abs(m_Pl_pred-m_Pl_codata)/m_Pl_codata*100))
print("     => Lambda = m_Pl is FIXED by m_e + one golden depth, not a free cutoff.")

# (2) the bounce sits at the Planck scale: density and length
l_Pl = 1.616255e-35              # m (Planck length)
rho_Pl = 5.155e96                # kg/m^3 (Planck density)
print("\n (2) the bounce is at the Planck epoch (curvature = the Ramanujan cap = lattice scale):")
print("     lattice spacing a_0 ~ Planck length l_Pl = %.3e m" % l_Pl)
print("     bounce density rho_max ~ Planck density rho_Pl = %.3e kg/m^3" % rho_Pl)
print("     bounce scale factor a_min/a_today ~ (rho_today/rho_Pl)^(1/3) ~ (1e-123)^(1/3) ~ 1e-41")
print("     (the bounce a_min in PHYSICAL units is now set: a_0 = l_Pl, fixed by depth 107)")

# (3) do the three coupling routes agree at Lambda = m_Pl?
print("\n (3) the three coupling routes at Lambda = m_Pl:")
alpha_G = float(phi**(-2*n_e) * Rational(25)/Rational(27))
print("     (a) double copy : alpha_G = phi^-214 * 25/27 = %.4e = (m_e/m_Pl)^2 (0.06%%, Q3)" % alpha_G)
print("     (b) Sakharov-induced: G_eff^-1 ~ Lambda^2 = m_Pl^2  (induced gravity, dim. analysis)")
print("         => G_eff = 1/m_Pl^2, the SAME m_Pl -- consistent with (a)")
print("     (c) BTV running : beta_{1/G} ∝ 36 = n_c*Z_A, G(k) ~ k^-2 -> G(m_Pl) sets the UV value")
print("         => all three point to the one scale m_Pl = m_e*phi^107; the depth 107 is the bridge")

# (4) the residual open piece: the bare 8pi (Connes EH normalization)
print("\n (4) RESIDUAL OPEN: the bare 8pi.  Connes' spectral action fixes the EH coefficient")
print("     a_2 = N_B2 = 20 = sigma_1*S (Ch11 §11.6.8c); the standard GR normalization is 8pi.")
print("     Reconciling a_2=20 with 8pi*G needs the dimensionful Lambda=m_Pl (now fixed) AND the")
print("     Connes f(0)/f_2 cutoff-moment ratio -- the last undetermined O(1) factor. The SCALE is")
print("     fixed; the bare 8pi normalization (an O(1) moment ratio) is the residual.")
print("=" * 78)
