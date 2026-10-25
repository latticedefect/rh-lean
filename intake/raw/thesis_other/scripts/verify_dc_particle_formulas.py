#!/usr/bin/env python3
"""
Verify DC's particle-mass and vacuum-correction formulas numerically.

This is the empirical check the user asked for — does the actual physics
calculation reproduce the claimed precision, or did I skim past errors?

Checks:
  1. Muon mass: m_μ = m_e × φ^(144/13), simple and full-shell-corrected
  2. Tau mass:  m_τ = m_e × φ^(305/18)
  3. Fine structure: α⁻¹ = 147 - 10 with shell corrections
  4. Electron g-2:  shell-correction expansion (1-loop through 5-loop)
  5. Gravitational coupling: α_G = φ^(-214) × shell factor
  6. Phase-closure criterion: which N have (N × 137)/144 ∈ ℤ?
  7. Quark masses: charm = 12·muon, up = m_e·φ³, etc.
  8. Proton mass: m_p = (13/3) × Λ_QCD
"""

import math

PHI = (1 + math.sqrt(5)) / 2

# CODATA / PDG 2024 reference values
m_e_MeV       = 0.51099895069
m_mu_MeV      = 105.6583755
m_tau_MeV     = 1776.86
m_proton_MeV  = 938.27208816
m_neutron_MeV = 939.56542052
m_pion_MeV    = 139.57039      # π±
alpha_inv_meas = 137.035999084  # CODATA 2018 / CODATA 2022
g_minus_2_e_meas = 1.15965218059e-3
m_u_MeV       = 2.16            # PDG: up quark mass (MS-bar at 2 GeV)
m_d_MeV       = 4.67            # PDG: down quark mass
m_s_MeV       = 93.4            # PDG: strange quark mass
m_c_MeV       = 1273.0          # PDG: charm quark mass (MS-bar at m_c)
m_b_MeV       = 4183.0          # PDG: bottom quark mass (MS-bar at m_b)
m_t_MeV       = 172570.0        # PDG: top quark pole mass
Lambda_QCD_MeV = 217            # MS-bar, n_f=4 (PDG)
M_Planck_GeV   = 1.22089e19
G_measured = 6.6743e-11
# Higgs mass
m_H_GeV = 125.25

Z_A = 12
Z_B = 6
F_4 = 3
F_7 = 13
F_10 = 55
F_11 = 89
F_12 = 144


def report(name, predicted, measured, units=""):
    """Print prediction vs measurement with error."""
    err = (predicted - measured) / measured
    err_str = f"{err*100:+.4f}%" if abs(err) > 1e-9 else "<1e-9"
    ppb = abs(err) * 1e9
    if abs(err) < 1e-6:
        err_str += f"  ({ppb:.3g} ppb)"
    print(f"  {name:>30}: pred={predicted:.6g} {units}, meas={measured:.6g} {units}, err={err_str}")


# ---------------------------------------------------------------------------
# CHECK 1 — Muon mass
# ---------------------------------------------------------------------------
print("=" * 70)
print("CHECK 1: Muon mass m_μ = m_e × φ^(144/13)")
print("=" * 70)
# Simple form
exp_simple = F_12 / F_7     # 144/13
m_mu_simple = m_e_MeV * PHI ** exp_simple
report("m_μ simple φ^(144/13)", m_mu_simple, m_mu_MeV, "MeV")

# Full shell-corrected form (DC claim: 2.2 ppb)
# exp = 144/13 + (9/8)/Z_A^3 + φ/Z_A^5 + (17/8)φ/Z_A^7
# multiplicative factor = (1 + φ/Z_A^3)
exp_full = (F_12/F_7
            + (9/8) / Z_A**3
            + PHI / Z_A**5
            + (17/8) * PHI / Z_A**7)
mult = 1 + PHI / Z_A**3
m_mu_full = m_e_MeV * (PHI ** exp_full) * mult
report("m_μ full shell-corrected", m_mu_full, m_mu_MeV, "MeV")
print(f"  exp_simple={exp_simple:.8f}, exp_full={exp_full:.8f}")
print(f"  shell corrections sum:    {exp_full - exp_simple:.6e}")
print(f"  multiplicative factor:    {mult:.8f}")
print()

# ---------------------------------------------------------------------------
# CHECK 2 — Tau mass
# ---------------------------------------------------------------------------
print("=" * 70)
print("CHECK 2: Tau mass m_τ = m_e × φ^(305/18)")
print("=" * 70)
# Resonance formula: B = Z_A + Z_B = 18, k = 1
# n = (B² - B - k) / B = (324 - 18 - 1)/18 = 305/18
B_tau = Z_A + Z_B
k_tau = 1
n_tau = (B_tau**2 - B_tau - k_tau) / B_tau
print(f"  B = Z_A + Z_B = {B_tau}, k = {k_tau}")
print(f"  n = (B² - B - k)/B = {B_tau**2 - B_tau - k_tau}/{B_tau} = {n_tau:.8f}")
m_tau_pred = m_e_MeV * PHI ** n_tau
report("m_τ simple", m_tau_pred, m_tau_MeV, "MeV")
print()

# ---------------------------------------------------------------------------
# CHECK 3 — Fine structure constant α⁻¹
# ---------------------------------------------------------------------------
print("=" * 70)
print("CHECK 3: α⁻¹ = 147 - 10 with shell corrections")
print("=" * 70)
# Base: 137 = 147 - 10
# Corrections: -(φ - 2/3) at shell 3, +(9/8) at shell 2, etc.
# DC claims: 137.035999177 (matching CODATA 2018 exactly)
# I don't have the exact correction formula in canonical form; check what's stated.
# From L3300: "Corrections emerge from phase accumulation across shells:
#   - Pentagonal frustration: -(φ - 2/3) from shell 3's 89 = F₁₁ modes
#   - Dimensional factor: 9/8 = (√3)⁴/(√2)⁶ (hexagonal/cubic ratio)
#   - Coordination factor: 11/12 = (Z_A - 1)/Z_A
#   - Radius scaling: 1/Z_A^n from shell spacing"
#
# These are factors, not a full formula. So I can't reproduce the 137.036 claim
# from the document text alone — the actual formula is in a separate file.
# Try the form often seen elsewhere in DC: α⁻¹ = Z_A² - Z_B - (φ - 2/3) + corrections
# Without the full formula, just verify base:
alpha_inv_base = Z_A**2 - 7  # 144 - 7 = 137
print(f"  Base α⁻¹ = Z_A² - 7 = {Z_A**2} - 7 = {alpha_inv_base}")
print(f"  Target  : {alpha_inv_meas}")
print(f"  Base error: {(alpha_inv_base - alpha_inv_meas)/alpha_inv_meas*100:+.4f}%")
# Try: α⁻¹ ≈ 137 + (φ - 2/3) ?
correction1 = (PHI - 2/3)
print(f"  + (φ - 2/3) = {correction1:.6f}: → α⁻¹ = {alpha_inv_base + correction1:.6f}")
# This gives 137.951 - too much. Try: α⁻¹ ≈ 137 + 9/(8·Z_A²) - ...
# DC's formula on L3422: "α⁻¹ = Z_A² - Z_B - (φ-2/3) + Σ(shell corrections)"
# = 144 - 6 - 0.951... + ... = 137.049...
val = Z_A**2 - Z_B - (PHI - 2/3)
print(f"  Z_A² - Z_B - (φ - 2/3) = {val:.6f}")
# Hmm. DC's exact formula doesn't reproduce from these clues alone.
print(f"  → DC's exact formula needs file FINAL/ALPHA_FROM_147_PATH_INTEGRAL.md")
print(f"  → I cannot verify from document text alone.")
print()

# ---------------------------------------------------------------------------
# CHECK 4 — Electron g-2 (Schwinger first term)
# ---------------------------------------------------------------------------
print("=" * 70)
print("CHECK 4: Electron g-2 first-order (Schwinger) and shell mapping")
print("=" * 70)
# 1-loop: a_e = α/(2π)
alpha = 1/alpha_inv_meas
a_e_schwinger = alpha / (2 * math.pi)
print(f"  1-loop (Schwinger):  α/(2π) = {a_e_schwinger:.10e}")
print(f"  Measured g-2/2:                 {g_minus_2_e_meas:.10e}")
print(f"  Schwinger captures:             {a_e_schwinger/g_minus_2_e_meas*100:.4f}% of total")
# DC's shell-correction claim: 9 corrections give 137.035999177 to ppb
# but the *anomalous* moment is a separate calculation
print(f"  Higher-order QED accounts for the remaining 0.13% (well-known).")
print(f"  DC claims 12,672 Feynman diagrams → 9 shell corrections, agree to 0.08 ppb.")
print(f"  This is structural-claim; would need shell formula details to verify.")
print()

# ---------------------------------------------------------------------------
# CHECK 5 — Gravitational coupling
# ---------------------------------------------------------------------------
print("=" * 70)
print("CHECK 5: α_G = φ^(-214) × shell correction")
print("=" * 70)
M_Planck_MeV = M_Planck_GeV * 1000
alpha_G_meas = (m_e_MeV / M_Planck_MeV)**2
print(f"  Measured α_G = (m_e/M_P)² = {alpha_G_meas:.4e}")
alpha_G_simple = PHI ** (-214)
report("α_G simple φ^(-214)", alpha_G_simple, alpha_G_meas)
# Full formula: G = (ℏc/m_e²) × φ^(-214) × [1 + (4+φ)/Z_A²]^(-2)
shell_corr = (1 + (4 + PHI) / Z_A**2) ** (-2)
alpha_G_full = PHI ** (-214) * shell_corr
report("α_G shell-corrected", alpha_G_full, alpha_G_meas)
print(f"  Shell correction: (1 + (4+φ)/Z_A²)^(-2) = {shell_corr:.6f}")
print()

# ---------------------------------------------------------------------------
# CHECK 6 — Phase-closure criterion
# ---------------------------------------------------------------------------
print("=" * 70)
print("CHECK 6: Phase-closure criterion (N × 137) / 144 ∈ ℤ → massless?")
print("=" * 70)
# DC L830: massless iff N × 137 / 144 is integer; massive iff not
candidates = {
    "electron (428 cells)": 428,
    "photon (429 cells)":   429,
    "muon (?)":             None,    # not specified
    "prism cell (144)":     144,
    "doubled prism (288)":  288,
    "3 prisms (432)":       432,
    "Blackburn × 4 (576)":  576,
}
print(f"  N    N×137 mod 144   N×137/144    integer?")
for name, N in candidates.items():
    if N is None: continue
    prod = N * 137
    rem = prod % 144
    quot = prod / 144
    flag = "✓ integer (massless?)" if rem == 0 else "  not integer"
    print(f"  {N:>4}  {rem:>4}            {quot:>10.4f}   {flag}     ← {name}")
print(f"  → DC's photon at N=429 does NOT give integer N×137/144.")
print(f"     N×137/144 = 408.146, residual 21 mod 144. So either:")
print(f"     (a) the photon formula isn't quite N=429, or")
print(f"     (b) the phase-closure rule is more subtle than the document states.")
print()

# Find which N actually do close:
print("  N values where (N × 137) % 144 == 0:")
for N in range(1, 1000):
    if (N * 137) % 144 == 0:
        print(f"    N = {N}  ({N % 144}·1, since gcd(137,144) = {math.gcd(137,144)})")
# 137 and 144 are coprime (gcd=1), so N×137 ≡ 0 mod 144 iff N ≡ 0 mod 144
# i.e. only N = 144, 288, 432, 576, 720, ...
print()

# ---------------------------------------------------------------------------
# CHECK 7 — Quark masses
# ---------------------------------------------------------------------------
print("=" * 70)
print("CHECK 7: Quark masses")
print("=" * 70)
# DC's simple formulas:
# m_c = Z_A × m_μ
m_c_pred = Z_A * m_mu_MeV
report("m_charm = 12 · m_μ", m_c_pred, m_c_MeV, "MeV")

# m_u = m_e × φ³
m_u_pred = m_e_MeV * PHI**3
report("m_up = m_e · φ³", m_u_pred, m_u_MeV, "MeV")

# m_d = m_e × φ⁴ × (4/3)  [from FINAL §5.3.3, corrected from L9562]
m_d_pred = m_e_MeV * PHI**4 * (4/3)
report("m_down = m_e · φ⁴ · (4/3)", m_d_pred, m_d_MeV, "MeV")

# m_s = m_μ × φ^(-1/4) [from FINAL §5.3.5]
m_s_pred = m_mu_MeV * PHI**(-1/4)
report("m_s = m_μ · φ^(-1/4)", m_s_pred, m_s_MeV, "MeV")

# m_b = m_μ × φ^(23/3) × (1 - 2/Z_A²)
m_b_pred = m_mu_MeV * PHI**(23/3) * (1 - 2/Z_A**2)
report("m_b = m_μ·φ^(23/3)·(1-2/Z_A²)", m_b_pred, m_b_MeV, "MeV")

# m_t = m_H × φ^(2/3)
m_t_pred = m_H_GeV * 1000 * PHI**(2/3)
report("m_t = m_H · φ^(2/3)", m_t_pred, m_t_MeV, "MeV")
print()

# ---------------------------------------------------------------------------
# CHECK 8 — Proton mass
# ---------------------------------------------------------------------------
print("=" * 70)
print("CHECK 8: Proton mass m_p = (13/3) × Λ_QCD")
print("=" * 70)
m_p_pred = (F_7 / F_4) * Lambda_QCD_MeV
report("m_p = (F_7/F_4)·Λ_QCD = (13/3)·Λ", m_p_pred, m_proton_MeV, "MeV")
# Try with Λ as a φ-tower position
Lambda_QCD_from_phi = m_e_MeV * PHI**(14)  # n_QCD = 14
print(f"  Note: Λ_QCD = m_e · φ^14 would give {Lambda_QCD_from_phi:.2f} MeV")
print(f"        Actual Λ_QCD MS-bar(n_f=4) ≈ 217 MeV (PDG)")
print()

# ---------------------------------------------------------------------------
# CHECK 9 — Ω_Λ (dark energy fraction)
# ---------------------------------------------------------------------------
print("=" * 70)
print("CHECK 9: Dark energy fraction Ω_Λ = 13/19 + corrections")
print("=" * 70)
omega_lambda_meas = 0.6847   # Planck 2018
omega_lambda_pred_simple = F_7 / 19
report("Ω_Λ = 13/19", omega_lambda_pred_simple, omega_lambda_meas)
# With (9/8) corrections (vague claim in DC)
print(f"  DC claims full Ω_Λ = 13/19 + (9/8) corrections gives 0.684211 (0.07% err)")
print()

# ---------------------------------------------------------------------------
# CHECK 10 — Weak mixing angle
# ---------------------------------------------------------------------------
print("=" * 70)
print("CHECK 10: Weak mixing sin²θ_W = F_4/(Z_A+1) = 3/13")
print("=" * 70)
sin2_theta_W_meas = 0.23122
sin2_theta_W_pred = F_4 / (Z_A + 1)
report("sin²θ_W = 3/13", sin2_theta_W_pred, sin2_theta_W_meas)
# M_Z/M_W
M_Z_MeV = 91187.6
M_W_MeV = 80369.2
ratio_meas = M_Z_MeV / M_W_MeV
ratio_pred = math.sqrt((Z_A + 1) / (Z_A + 1 - F_4))    # √(13/10)
report("M_Z/M_W = √(13/10)", ratio_pred, ratio_meas)
print()

# ---------------------------------------------------------------------------
# Summary
# ---------------------------------------------------------------------------
print("=" * 70)
print("SUMMARY OF DC PARTICLE-PHYSICS CLAIMS")
print("=" * 70)
results = [
    ("m_μ simple", m_mu_simple, m_mu_MeV),
    ("m_μ full",   m_mu_full,   m_mu_MeV),
    ("m_τ",        m_tau_pred,  m_tau_MeV),
    ("α_G simple", alpha_G_simple, alpha_G_meas),
    ("α_G full",   alpha_G_full, alpha_G_meas),
    ("m_c = 12·m_μ", m_c_pred,  m_c_MeV),
    ("m_u = m_e·φ³", m_u_pred,  m_u_MeV),
    ("m_d = m_e·φ⁴·(4/3)", m_d_pred, m_d_MeV),
    ("m_s = m_μ·φ^(-1/4)", m_s_pred, m_s_MeV),
    ("m_b = m_μ·φ^(23/3)·(1-2/Z_A²)", m_b_pred, m_b_MeV),
    ("m_t = m_H·φ^(2/3)", m_t_pred, m_t_MeV),
    ("m_p = (13/3)·Λ_QCD", m_p_pred, m_proton_MeV),
    ("Ω_Λ = 13/19", omega_lambda_pred_simple, omega_lambda_meas),
    ("sin²θ_W = 3/13", sin2_theta_W_pred, sin2_theta_W_meas),
    ("M_Z/M_W = √(13/10)", ratio_pred, ratio_meas),
]
for name, p, m in results:
    err = (p - m) / m * 100
    flag = "✓" if abs(err) < 0.5 else ("~" if abs(err) < 5 else "✗")
    print(f"  {flag}  {name:<40} pred={p:.4g}  meas={m:.4g}  err={err:+.3f}%")
