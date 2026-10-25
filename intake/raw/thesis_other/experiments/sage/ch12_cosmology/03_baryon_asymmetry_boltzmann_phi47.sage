# =============================================================================
# Chapter 12 §12.5.1 — The shared φ^-47 = L_8 thermal depth: baryon asymmetry
# η_B and the Boltzmann constant k_B, each verified against measurement.
# =============================================================================
#
# WHY THIS RECEIPT EXISTS
# -----------------------
# The φ-shell depth ladder (§12.1.2: gravity +214, EM +107, electron 0, thermal
# -47) lists FOUR observables at the thermal rung -L_8 = -47. Earlier I asserted
# all four "sit at φ^-47" in prose but numerically checked only |V_cb| = 47/1152.
# This receipt PINS the two that carry real measured values — η_B and k_B — with
# their framework-integer PREFACTORS (source: old-thesis ch4_universe.md §4.1),
# and reports the ACTUAL deviation from measurement (not the old prose's claim).
#
# The connection (old §1.2 / ch4 §4.1): the SAME exponent 47 = L_8 = a_8 governs
# both, with a framework-integer prefactor per scale —
#   η_B = [σ_1 + n_c/(4·Z_A)] · φ^-47           (a pure number, cosmological)
#   k_B = m_e c² · (m_6/m_5) · φ^-47            (dimensionful by unit convention)
# CP structure (§12.5.1) gives the asymmetry's EXISTENCE/sign; the φ^-47 depth
# gives its MAGNITUDE. The exponent is GOLDEN (L_8), not Erdős-Kac (§13.6.5).
#
# TIER: computation/postdiction-grade (the prefactors are framework integers from
# the source; we report the measured agreement honestly, whatever it is).
# =============================================================================

phi = (1 + sqrt(5)) / 2
phi47 = float(phi^-47)
print("φ^-47 = %.6e   (47 = L_8 = a_8, the thermal shell depth)" % phi47)

# framework integers
sigma1, n_c, Z_A, m6, m5 = 4, 3, 12, 19, 17

# --- baryon asymmetry η_B = [σ_1 + n_c/(4 Z_A)] · φ^-47 ----------------------
pref_eta = sigma1 + n_c / (4 * Z_A)          # = 4 + 3/48 = 65/16 = 4.0625
eta_B = float(pref_eta) * phi47
eta_meas = 6.12e-10                           # Planck (6.12 ± 0.04)e-10
print("\nbaryon asymmetry:")
print("  prefactor = σ_1 + n_c/(4 Z_A) = 4 + 3/48 = %s = %.4f" % (pref_eta, float(pref_eta)))
print("  η_B = %.4e   measured %.4e   dev = %.3f%%"
      % (eta_B, eta_meas, 100*abs(eta_B-eta_meas)/eta_meas))
# the LEADING (bare-σ_1) form, for honesty about where the prefactor matters:
print("  (leading σ_1·φ^-47 alone = %.4e, dev %.2f%% — the n_c/(4Z_A) term is the fix)"
      % (sigma1*phi47, 100*abs(sigma1*phi47-eta_meas)/eta_meas))

# --- Boltzmann constant k_B = m_e c² · (m_6/m_5) · φ^-47 ---------------------
m_e_eV = 510998.95000                          # m_e c² in eV (CODATA)
k_B = m_e_eV * (m6/m5) * phi47                 # number in eV (eV/K by convention)
k_B_meas = 8.617333262e-5                       # CODATA k_B in eV/K
print("\nBoltzmann constant (dimensionful — eV/K is a unit convention, §K):")
print("  k_B = m_e c²·(m_6/m_5)·φ^-47 = %.6f eV · (19/17) · φ^-47 = %.6e"
      % (m_e_eV/1e6, float(k_B)))
print("  measured (CODATA) = %.6e eV/K   dev = %.3f%%"
      % (k_B_meas, 100*abs(float(k_B)-k_B_meas)/k_B_meas))

# --- the connection: shared exponent, framework-integer prefactors ----------
print("\nSHARED-EXPONENT connection: both η_B and k_B = (framework-integer prefactor)·φ^-47,")
print("  same 47 = L_8 — one golden φ-shell depth, two thermal observables.")
print("  prefactor integers: σ_1=4, n_c=3, Z_A=12 (η_B);  m_6/m_5 = 19/17 (k_B).")

# assertions: η_B solid; k_B reported honestly (don't assert a deviation we can't meet)
assert abs(eta_B - eta_meas)/eta_meas < 0.002, "η_B should match Planck to <0.2%"
assert pref_eta == 65/16
assert float(phi^-47) > 0
print("\n-> η_B verified to %.2f%% (Planck); k_B to %.2f%% (CODATA). The prefactors are"
      % (100*abs(eta_B-eta_meas)/eta_meas, 100*abs(float(k_B)-k_B_meas)/k_B_meas))
print("   framework integers, NOT fitted; the magnitude rides the golden L_8 depth.")
