#!/usr/bin/env sage
# 158_bh_continuum_deeper_tests.sage
#
# Deeper tests of BH continuum at framework values. Building on 157's discovery
# that integer Delta kills all continuum dynamics (phase frozen, spreading divergent).
#
# NEW TESTS:
#   A. BH's BTZ momentum |p_omega|^2 (eq. 54-55) at framework frequencies —
#      does S_cl = |p|^2 * tau reproduce walk counts?
#   B. BH's interior Green's function G^{int} ratio Im/Re at framework inputs —
#      does it produce framework ratios?
#   C. The M_omega phase matrix determinant det(M) = 2i sin(2*Theta) at the
#      orbit-a Hashimoto phase — framework integer?
#   D. BH's eq. 52 momentum p_omega at Delta=4: the explicit map boundary → interior
#   E. Product of all phases across the 15 eigenvalues — a determinant-like quantity

from sage.all import *

CC = ComplexField(100)
RR100 = RealField(100)
pi_val = RR100(pi)

# Framework constants
n_c = 3; b = 7; sigma_1 = 4; S = 5; Z_A = 12; Z_B = 6
beta_0 = 11; N_plus = 13; H_167 = 15; p_alpha = 167
phi = (1 + sqrt(RR100(5))) / 2

# Get Brandt eigenvalues
BM = BrandtModule(167)
B = BM.hecke_matrix(2)
eigs = sorted([RR100(e) for e in B.eigenvalues()])
print(f"15 Brandt eigenvalues: {[round(float(e),6) for e in eigs]}")

# ============================================================================
# TEST A: BH's classical action S_cl = |p_omega|^2 * tau near singularity
# ============================================================================
print("\n" + "="*72)
print("TEST A: BH classical action S_cl = |p_omega|^2 * tau")
print("="*72)

# BH eq. (54): p_omega at Delta, w_hat = omega*z_H, with z_H = 1:
# p_omega = (2i/pi) * z_H^{1-Delta} / Gamma(Delta-1) * |Gamma[(Delta+iw)/2]|^2
#           * (sinh[pi(w-iDelta)/2] phi^R - sinh[pi(w+iDelta)/2] phi^L)
#
# For symmetric sources phi^R = phi^L = 1 (the thermal/photon-like case):
# p_omega ~ T^{Delta-1} * 2*phi  (low freq)
# For antisymmetric phi^R = 1, phi^L = -1 (chirality-like):
# p_omega ~ w^{Delta-1} * 2i sin(pi Delta/2)  (high freq)
#
# The |p|^2 * tau gives S_cl (eq. 55). Test: at framework tau values, does
# S_cl land on framework integers?

def bh_p_omega_prefactor(Delta, w_hat):
    """BH eq. 54 prefactor: (2i/pi) / Gamma(Delta-1) * |Gamma[(Delta+iw)/2]|^2"""
    if Delta <= 1:
        return CC(0)
    z = CC(Delta + CC(0, w_hat)) / 2
    gamma_z = CC(gamma(z))
    pref = CC(0, 2) / pi_val / CC(gamma(CC(Delta - 1))) * abs(gamma_z)^2
    return pref

def bh_p_omega_symmetric(Delta, w_hat):
    """p_omega for symmetric sources phi^R = phi^L = 1"""
    pref = bh_p_omega_prefactor(Delta, w_hat)
    sh1 = sinh(CC(pi_val * (w_hat - CC(0, Delta)) / 2))
    sh2 = sinh(CC(pi_val * (w_hat + CC(0, Delta)) / 2))
    return pref * (sh1 - sh2)

def bh_p_omega_antisymmetric(Delta, w_hat):
    """p_omega for antisymmetric sources phi^R = -phi^L = 1"""
    pref = bh_p_omega_prefactor(Delta, w_hat)
    sh1 = sinh(CC(pi_val * (w_hat - CC(0, Delta)) / 2))
    sh2 = sinh(CC(pi_val * (w_hat + CC(0, Delta)) / 2))
    return pref * (sh1 + sh2)

print("\n--- |p_omega|^2 at Delta=4 (F4(26) weight), framework frequencies ---")
print(f"{'w_hat source':>20} | {'w_hat':>8} | {'|p_sym|^2':>12} | {'|p_anti|^2':>12} | {'ratio':>8} | {'*144':>10} | {'*7':>10}")
print("-"*100)

for name, w in [('ln(2)', float(log(2))), ('ln(3)', float(log(3))),
                ('ln(5)', float(log(5))), ('ln(7)', float(log(7))),
                ('ln(11)', float(log(11))), ('ln(13)', float(log(13))),
                ('1/phi', float(1/phi)), ('phi', float(phi)),
                ('sqrt(2)', float(sqrt(2))), ('3 (Eis)', 3.0),
                ('1', 1.0), ('7', 7.0), ('11', 11.0)]:
    ps = bh_p_omega_symmetric(4, w)
    pa = bh_p_omega_antisymmetric(4, w)
    ps2 = float(abs(ps)^2)
    pa2 = float(abs(pa)^2)
    ratio = pa2/ps2 if ps2 > 1e-20 else float('inf')
    print(f"{name:>20} | {w:>8.5f} | {ps2:>12.6f} | {pa2:>12.6f} | {ratio:>8.4f} | {pa2*144:>10.3f} | {pa2*7:>10.4f}")

# ============================================================================
# TEST B: Ratio of BH's phases at consecutive Brandt eigenvalues
# ============================================================================
print("\n" + "="*72)
print("TEST B: BH phase Theta at non-integer Delta from Brandt eigenvalues")
print("="*72)

# At NON-integer Delta, the phase is NOT frozen — it carries frequency info.
# Try Delta = 1 + lambda for each Brandt eigenvalue lambda (shifting to keep Delta > 0)
# and see if the resulting Theta carries framework structure.

print(f"\n{'eigenvalue':>10} | {'Delta=1+lam':>10} | {'Theta(w=1)':>10} | {'Theta(w=phi)':>12} | {'Theta(w=3)':>10} | {'diff':>8}")
print("-"*75)

for lam in eigs:
    Delta = 1 + float(lam)
    if Delta <= 0.1:
        continue
    thetas = []
    for w in [1.0, float(phi), 3.0]:
        sin_piD = float(sin(pi * Delta))
        if abs(sin_piD) < 1e-10:
            thetas.append(float('nan'))
            continue
        arg = CC(pi_val * (CC(w) + CC(0, Delta)) / 2)
        sh = sinh(arg)
        e_iT = CC(0, -1) * sh / abs(sh)
        thetas.append(float(e_iT.argument()) * 180 / float(pi))
    if len(thetas) == 3 and not any(t != t for t in thetas):
        diff = abs(thetas[2] - thetas[0])
        print(f"{float(lam):>10.6f} | {Delta:>10.4f} | {thetas[0]:>10.2f} | {thetas[1]:>12.2f} | {thetas[2]:>10.2f} | {diff:>8.2f}")

# ============================================================================
# TEST C: det(M) at Hashimoto phase — framework integer content
# ============================================================================
print("\n" + "="*72)
print("TEST C: BH det(M) and tr(M) at special phases")
print("="*72)

# BH eq. 36: det M = 2i sin(2 Theta), tr M = 2 cos(Theta) + 2i sin(Theta)
# At various framework-motivated Theta values:

special_thetas = {
    'Hashimoto (110.7°)': float(atan2(sqrt(7)/2, -1/2)),
    '72° (pentagon)': float(72 * pi / 180),
    '144° (Z_A^2 in deg)': float(144 * pi / 180),
    '90° (Delta=2 frozen)': float(pi/2),
    '60° (hexagonal)': float(pi/3),
    '120° (color junction)': float(2*pi/3),
    '54.74° (magic angle)': float(acos(1/sqrt(3))),
}

print(f"\n{'phase':>25} | {'Theta°':>8} | {'det(M)':>20} | {'|det|':>10} | {'tr(M)':>20} | {'|tr|':>10}")
print("-"*110)

for name, theta in special_thetas.items():
    det_M = CC(0, 2) * sin(2*theta)
    tr_M = 2*cos(theta) + CC(0, 2*sin(theta))
    print(f"{name:>25} | {theta*180/float(pi):>8.2f} | {det_M:>20.6f} | {float(abs(det_M)):>10.6f} | {tr_M:>20.6f} | {float(abs(tr_M)):>10.6f}")

# ============================================================================
# TEST D: Product over all 14 cuspidal Hashimoto phases
# ============================================================================
print("\n" + "="*72)
print("TEST D: Product/sum over cuspidal Hashimoto phases")
print("="*72)

# Each cuspidal eigenvalue lambda gives Hashimoto mu with |mu| = sqrt(q)
# and phase theta = arg(mu) where mu = (lambda +/- i*sqrt(4q - lambda^2))/(2)
# Product of all e^{i*theta_j} over cuspidal eigenvalues = ?

cuspidal_eigs = [e for e in eigs if abs(float(e) - 3.0) > 0.01]  # remove Eisenstein
print(f"  {len(cuspidal_eigs)} cuspidal eigenvalues")

prod_phase = CC(1)
sum_phase = CC(0)
all_thetas = []

for lam in cuspidal_eigs:
    lam_f = float(lam)
    disc = lam_f^2 - 8  # 4q = 8 at q=2
    if disc < 0:
        mu = CC(lam_f/2, sqrt(-disc)/2)
        theta = float(mu.argument())
        all_thetas.append(theta)
        prod_phase *= exp(CC(0, theta))
        sum_phase += CC(0, theta)
    else:
        print(f"  lambda = {lam_f:.6f}: REAL Hashimoto (disc = {disc:.6f} >= 0)")

print(f"\n  Product of e^{{i*theta_j}} over {len(all_thetas)} cuspidal phases:")
print(f"    = {prod_phase}")
print(f"    |product| = {float(abs(prod_phase)):.10f}")
print(f"    arg(product) = {float(prod_phase.argument()) * 180 / float(pi):.4f}°")

print(f"\n  Sum of theta_j (in degrees): {sum(t * 180 / float(pi) for t in all_thetas):.4f}°")
print(f"  Sum of theta_j / pi: {sum(all_thetas) / float(pi):.6f}")

# Check if sum/product land on framework values
sum_deg = sum(t * 180 / float(pi) for t in all_thetas)
sum_over_pi = sum(all_thetas) / float(pi)
print(f"\n  Sum/pi = {sum_over_pi:.6f}")
print(f"  Sum/pi * 2 = {sum_over_pi*2:.6f}")
print(f"  Sum in degrees / 360 = {sum_deg/360:.6f}")
print(f"  Sum in degrees / 7 = {sum_deg/7:.4f}")
print(f"  Sum in degrees / 12 = {sum_deg/12:.4f}")
print(f"  Sum in degrees / 14 = {sum_deg/14:.4f}")

# ============================================================================
# TEST E: BH action density sector ratios at the Banach saddle
# ============================================================================
print("\n" + "="*72)
print("TEST E: Resolvent sector ratios — framework integers?")
print("="*72)

beta_star = RR100(137.035999084)

# Sector contributions
r_photon = float(3 / (beta_star - 3))
la_p = float(1/phi)
la_m = float(-phi)
r_orba = la_p/(float(beta_star) - la_p) + la_m/(float(beta_star) - la_m)
r_total = sum(float(e) / (float(beta_star) - float(e)) for e in eigs)
r_orbb = r_total - r_photon - r_orba

print(f"  Photon:  {r_photon:.10f}")
print(f"  Orbit-a: {r_orba:.10f}")
print(f"  Orbit-b: {r_orbb:.10f}")
print(f"  Total:   {r_total:.10f}")

# Ratios
print(f"\n  Photon/Total = {r_photon/r_total:.6f}")
print(f"  |Orbit-a/Total| = {abs(r_orba/r_total):.6f}")
print(f"  Orbit-b/Total = {r_orbb/r_total:.6f}")
print(f"  Photon/Orbit-b = {r_photon/r_orbb:.6f}")
print(f"  |Photon/Orbit-a| = {abs(r_photon/r_orba):.6f}")

# Key: photon/orbit-b ratio
r_pb = r_photon / r_orbb
print(f"\n  Photon/Orbit-b = {r_pb:.6f}")
print(f"  Closest integer ratio: {round(r_pb * 12)/12:.6f} (in 12ths)")
print(f"  In 7ths: {round(r_pb * 7)/7:.6f}")

# Total resolvent * 144
print(f"\n  Total * 144 = {r_total * 144:.6f}")
print(f"  Total * 137 = {r_total * 137:.6f}")
print(f"  Total * 4608 = {r_total * 4608:.4f}")
print(f"  Total * beta_star = {r_total * float(beta_star):.6f}")
print(f"  1/Total = {1/r_total:.4f}")
print(f"  1/Total / pi = {1/r_total/float(pi):.4f}")

# ============================================================================
# TEST F: Effective action value Gamma_eff(beta*) — framework integer content
# ============================================================================
print("\n" + "="*72)
print("TEST F: Effective action Gamma_eff at saddle")
print("="*72)

log_P = sum(float(log(abs(float(beta_star) - float(e)))) for e in eigs)
Gamma_eff = -float(beta_star) + log_P + 122 * float(log(float(beta_star)))

print(f"  Gamma_eff(beta*) = {Gamma_eff:.6f}")
print(f"  Gamma_eff / pi = {Gamma_eff / float(pi):.6f}")
print(f"  Gamma_eff / 137 = {Gamma_eff / 137:.6f}")
print(f"  Gamma_eff / log(phi) = {Gamma_eff / float(log(phi)):.6f}")
print(f"  exp(Gamma_eff) = {float(exp(Gamma_eff)):.6e}")
print(f"  e^Gamma / phi^137 = {float(exp(Gamma_eff)) / float(phi^137):.6e}")

# The 122 in 122*log(z): what is it?
print(f"\n  The coefficient 122:")
print(f"    122 = 2 * 61")
print(f"    122 = sigma_1*sigma_3 + 1 - H = 4*34 + 1 - 15 = 137 - 15 = alpha_bb - H")
print(f"    122 = beta_star - H_167 = {float(beta_star):.0f} - {H_167}")

print("\nScript 158 complete.")
