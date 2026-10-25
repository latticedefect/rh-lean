# =============================================================================
# 04_alpha_G_postdiction.sage  —  the gravitational coupling as a golden-power
#                                  postdiction (Chapter 12 §12.1.2)
#
# WHAT THIS VERIFIES
# ------------------
# The framework reads gravity as the *compression* elastic response of the FCC
# primon crystal, sitting at TWICE the golden-power depth of electromagnetism:
# EM at n_e = 107, gravity at 2*n_e = 214 (the gauge^2 / double-copy doubling,
# three independent derivations in §12.1.3). With the forced integer prefactor
# this gives a parameter-free closed form for the gravitational coupling:
#
#     alpha_G  =  phi^(-214) * (S^2 / dim J3(O))  =  phi^(-214) * (25 / 27)
#
# where
#     214 = 2 * n_e          gravitational depth = 2x the electron phi-depth 107
#      25 = S^2              S = 5 = coplanar-neighbour count (the EM/coplanar
#                            interface squared)
#      27 = n_c^3 = 3^3      = dim J3(O) (the exceptional Albert algebra) and
#                            = |det B2(167)| (the 24D-Monster cap; Ch 6 §6.4)
#
# This is a POSTDICTION, not a 15-digit forced result like alpha (the honest tier
# line of fresh_start/33): the integer prefactor 25/27 and the depth 214 are
# framework-derived, and we test the resulting number against the measured
# gravitational coupling of the electron,
#
#     alpha_G(measured) = G * m_e^2 / (hbar * c)        [CODATA 2018]
#
# the standard dimensionless gravitational fine-structure analogue.
#
# TIER: [computation] for the integer prefactor + the numerical agreement;
#       [identification] for the one-eigenvalue / double-copy depth reading.
#       Cross-checked independently in Wolfram (point in 05_*, see report).
#
# Companion: 01_dark_energy_density.sage uses the SAME 2*n_e=214 depth for the
# dark-energy density u_Lambda; this file isolates the alpha_G number that §12.1.2
# previously stated from Lean lemmas + prose arithmetic with no standalone receipt.
# =============================================================================

from mpmath import mp, mpf, sqrt, log

mp.dps = 50  # 50 decimal digits — far beyond the ~0.06% claim, to expose any error

# --- framework integers (all forced; see §4.3.5 the 3-4-5 triangle, §6.4 det A) ---
n_e   = 214 // 2          # electron phi-depth = 107
depth = 2 * n_e           # gravitational depth = 214 = 2 * 107  (double copy)
S     = 5                 # coplanar neighbours  (hypotenuse of the 3-4-5 cell triangle)
n_c   = 3                 # colours / perpendicular planes
num   = S**2              # 25 = S^2
den   = n_c**3            # 27 = n_c^3 = dim J3(O) = |det B2(167)|

phi = (1 + sqrt(5)) / 2

assert depth == 214,        "gravitational depth must be 214 = 2*n_e"
assert num == 25 and den == 27, "prefactor must be 25/27 = S^2 / n_c^3"

alpha_G_pred = phi**(-depth) * (mpf(num) / den)

# --- measured gravitational coupling of the electron (CODATA 2018) ---
G    = mpf('6.67430e-11')          # Newton constant            [m^3 kg^-1 s^-2]
m_e  = mpf('9.1093837015e-31')     # electron mass              [kg]
hbar = mpf('1.054571817e-34')      # reduced Planck constant    [J s]
c    = mpf('299792458')            # speed of light             [m/s]

alpha_G_meas = G * m_e**2 / (hbar * c)

offset_pct = abs(alpha_G_pred - alpha_G_meas) / alpha_G_meas * 100

print("=" * 64)
print("  alpha_G = phi^(-214) * 25/27   (gravity = EM at double depth)")
print("=" * 64)
print(f"  depth          2*n_e        = {depth}")
print(f"  prefactor      S^2/n_c^3    = {num}/{den} = {mpf(num)/den}")
print(f"  phi^(-214)                  = {mp.nstr(phi**(-depth), 8)}")
print("-" * 64)
print(f"  alpha_G predicted           = {mp.nstr(alpha_G_pred, 8)}")
print(f"  alpha_G measured (G me^2/hc)= {mp.nstr(alpha_G_meas, 8)}")
print(f"  offset                      = {mp.nstr(offset_pct, 4)} %")
print("-" * 64)
# Chapter 12 §12.1.2 quotes pred 1.7507e-45, meas 1.7518e-45, 0.06%.
status = "PASS (< 0.1%)" if offset_pct < mpf('0.1') else \
         ("MARGINAL (< 1%)" if offset_pct < 1 else "FAIL (>= 1%)")
print(f"  STATUS: {status}   [postdiction tier — not a 15-digit forced result]")
print("=" * 64)
