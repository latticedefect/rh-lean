# =============================================================================
# Chapter 12 §12.3 — the ABSOLUTE dark-energy density closed form.
# =============================================================================
#
# The fraction Omega_Lambda = 13/19 (§12.3) fixes dark energy's SHARE; the
# framework also predicts its absolute density u_Lambda in a closed form built
# only from framework constants and the proton mass:
#
#   u_Lambda = (S/n_c) * phi^(-2 n_e) * (m_p/pi) / a^3 ,   a = hbar*c*pi / m_p
#
# with 2 n_e = 214 the gravitational depth (§12.2), S/n_c = 5/3 the
# coplanar-over-color ratio (same as the axial coupling g_A), m_p/pi ~ 299 MeV
# the primon tick, and a ~ 0.66 fm the primon spacing. Zero free parameters.
#
# TIER: prediction (computation-grade closed form; the Planck comparison is the
#       falsifiable test).
#
# CROSS-CHECK: this independently reproduces the framework's own receipt
#   fresh_derivation/30_dimensional_reduction/124_cosmological_constant_reduction.sage
#   (same u_Lambda = 5.228e-10, same "44.5 orders" reframing of the 120-orders CC
#   problem, same "one phi^-214 closes gravity at both ends" conclusion; supports
#   fresh_start/35 §L.4). Independent agreement, not a re-run.
# =============================================================================

import math

phi   = (1 + math.sqrt(5)) / 2
mp    = 938.27208816          # proton mass, MeV (PDG)
hbarc = 197.3269804           # MeV*fm
n_e   = 107                   # electron golden depth = Z_A*n_c^2 - 1
S, n_c = 5, 3

a          = hbarc * math.pi / mp          # primon spacing, fm
mp_over_pi = mp / math.pi                  # primon tick, MeV

# u_Lambda in MeV/fm^3, then convert to J/m^3
u_MeV_fm3 = (S / n_c) * phi**(-2 * n_e) * mp_over_pi / a**3
conv      = 1.602176634e-13 / 1e-45        # (MeV->J) / (fm^3->m^3)
u_Lambda  = u_MeV_fm3 * conv

planck = 5.251e-10            # Planck 2018 (Omega_Lambda=0.685, H0=67.4): rho_Lambda c^2, J/m^3
print("a           = %.4f fm"   % a)
print("m_p/pi      = %.2f MeV"  % mp_over_pi)
print("phi^-214    = %.4e"      % phi**(-2 * n_e))
print("u_Lambda    = %.4e J/m^3 (framework prediction)" % u_Lambda)
print("Planck 2018 = %.4e J/m^3" % planck)
print("offset      = %.2f%% (budget ~2.55%% on {Omega_Lambda, H0})"
      % (abs(u_Lambda - planck) / planck * 100))
assert abs(u_Lambda - planck) / planck < 0.005          # < 0.5%

# alternative reading: drop S/n_c, exponent 213 = n_c*71 (71 = Monster prime)
u_alt = phi**(-213) * mp_over_pi / a**3 * conv
print("\nalt phi^-213 = %.4e J/m^3  (offset %.2f%%, marginally disfavoured)"
      % (u_alt, abs(u_alt - planck) / planck * 100))
assert 213 == n_c * 71 and 214 - 1 == 213

print("\nDark-energy absolute density verified.")
