#!/usr/bin/env sage
# 159_bh_action_density_walk_counts.sage
#
# THE BIG TEST: does BH's banner action density s_omega (eq. 37), summed over
# framework eigenvalues as frequencies, reproduce the non-backtracking walk
# counts N_{B_k} = [4, 20, 18, 38, 60, 144]?
#
# The hypothesis: the framework's Ihara zeta = sum_k N_{B_k} u^k / k is the
# DISCRETE version of BH's continuum action. If we evaluate BH's s_omega at
# w_hat = lambda_j (each Brandt eigenvalue), the sum over j should reconstruct
# walk-count data.
#
# Also test: BH's near-singularity action S_cl = |p|^2 * tau (eq. 55) summed
# over all eigenvalue-frequencies at framework tau values.

from sage.all import *

CC = ComplexField(100)
RR100 = RealField(100)

# Framework constants
n_c = 3; b = 7; sigma_1 = 4; S = 5; Z_A = 12; Z_B = 6
beta_0 = 11; N_plus = 13; H_167 = 15; p_alpha = 167
phi = (1 + sqrt(RR100(5))) / 2

# Framework walk counts (non-backtracking)
NB = [4, 20, 18, 38, 60, 144]

# Brandt eigenvalues
BM = BrandtModule(167)
B = BM.hecke_matrix(2)
eigs = sorted([RR100(e) for e in B.eigenvalues()])

print("="*72)
print("159: BH action density → framework walk counts?")
print("="*72)

# ============================================================================
# TEST 1: |p_omega|^2 summed over eigenvalue-frequencies at Delta=2,3,4
# ============================================================================
print("\n" + "="*72)
print("TEST 1: Sum of |p_anti(lambda_j)|^2 over all 15 eigenvalues")
print("="*72)

def bh_p_anti_sq(Delta, w_hat):
    """BH eq. 54: |p_omega|^2 for antisymmetric sources at scaling dim Delta"""
    if Delta <= 1 or abs(w_hat) < 1e-15:
        return 0.0
    z = CC(Delta + CC(0, w_hat)) / 2
    try:
        gamma_z = CC(gamma(z))
        gamma_Dm1 = CC(gamma(CC(Delta - 1)))
    except:
        return 0.0
    pref = 2 / float(pi) / abs(gamma_Dm1) * abs(gamma_z)^2
    sh1 = sinh(CC(float(pi) * (w_hat - CC(0, Delta)) / 2))
    sh2 = sinh(CC(float(pi) * (w_hat + CC(0, Delta)) / 2))
    p = pref * (sh1 + sh2)
    return float(abs(p)^2)

for Delta in [2, 3, 4]:
    total = sum(bh_p_anti_sq(Delta, float(lam)) for lam in eigs)
    print(f"\n  Delta = {Delta}:")
    print(f"    Sum |p_anti(lambda_j)|^2 = {total:.6f}")
    print(f"    / H = {total / H_167:.6f}")
    print(f"    / sigma_1 = {total / sigma_1:.6f}")
    print(f"    / Z_A = {total / Z_A:.6f}")
    print(f"    / 144 = {total / 144:.6f}")
    print(f"    * 4 = {total * 4:.6f}")

    # Per-eigenvalue breakdown for Delta=4
    if Delta == 4:
        print(f"\n    Per-eigenvalue |p_anti|^2 at Delta=4:")
        for lam in eigs:
            val = bh_p_anti_sq(4, float(lam))
            print(f"      lambda = {float(lam):>10.6f}  |p|^2 = {val:>12.6f}  *144 = {val*144:>10.3f}")

# ============================================================================
# TEST 2: BH interior Green's function at eigenvalue frequencies
# ============================================================================
print("\n" + "="*72)
print("TEST 2: BH G^{F+} at Delta=2, w_hat = eigenvalues, tau = log(144)")
print("="*72)

euler_g = RR100('0.5772156649015328606065120900824024310421593359')

def bh_G_int(Delta, w_hat, tau):
    """BH eq. 94 interior Green's function"""
    z = CC(Delta + CC(0, w_hat)) / 2
    try:
        psi_val = CC(psi(z))
    except:
        return CC(0)
    coth_arg = CC(0, 1) * CC(float(pi)) * (CC(w_hat) + CC(0, Delta)) / 2
    try:
        coth_val = cosh(coth_arg) / sinh(coth_arg)
    except:
        return CC(0)
    inv_G = CC(tau) - CC(euler_g) - psi_val.real() - CC(0, 1) * CC(float(pi)) / 2 * coth_val
    if abs(inv_G) < 1e-30:
        return CC(0)
    return 1 / inv_G

tau_NB6 = float(log(144))  # tau at the cavity backbone

print(f"\n  tau = log(144) = {tau_NB6:.6f}")
sum_ReG = 0
sum_ImG = 0
for Delta in [2]:
    print(f"\n  Delta = {Delta}:")
    for lam in eigs:
        G = bh_G_int(Delta, float(lam), tau_NB6)
        reG = float(G.real())
        imG = float(G.imag())
        sum_ReG += reG
        sum_ImG += imG
    print(f"    Sum Re G = {sum_ReG:.6f}")
    print(f"    Sum Im G = {sum_ImG:.6f}")
    print(f"    Sum Re G * 15 = {sum_ReG * 15:.6f}")
    print(f"    Sum Re G * 144 = {sum_ReG * 144:.6f}")

# ============================================================================
# TEST 3: Walk-count reconstruction from resolvent poles
# ============================================================================
print("\n" + "="*72)
print("TEST 3: Walk counts from resolvent — verifying N_{B_k}")
print("="*72)

# The non-backtracking walk counts are computed via Bass-Hashimoto:
# p_0 = I, p_1 = B, p_k = B*p_{k-1} - q*p_{k-2} with q=2
# N_{B_k} = Tr(p_k)

# Alternatively: N_{B_k} = sum_j p_k(lambda_j) where p_k is Chebyshev-like
# p_k(x) defined by p_0=1, p_1=x, p_k = x*p_{k-1} - 2*p_{k-2}

def nb_polynomial(k, x):
    """Non-backtracking polynomial p_k(x) at q=2"""
    if k == 0: return 1
    if k == 1: return x
    p_prev2 = 1
    p_prev1 = x
    for i in range(2, k+1):
        p_curr = x * p_prev1 - 2 * p_prev2
        p_prev2 = p_prev1
        p_prev1 = p_curr
    return p_curr

print(f"\n  k | N_B_k (direct) | sum p_k(lambda_j) | framework | match?")
print(f"  " + "-"*70)

for k in range(1, 7):
    NB_direct = NB[k-1] if k <= len(NB) else '?'
    NB_from_eigs = sum(nb_polynomial(k, float(lam)) for lam in eigs)
    print(f"  {k} | {NB_direct:>14} | {NB_from_eigs:>17.6f} | {NB_direct:>9} | {'✓' if abs(NB_from_eigs - NB_direct) < 0.01 else '✗' if isinstance(NB_direct, int) else '?'}")

# Extended to k=7..12
print(f"\n  Extended walk counts k=7..12:")
for k in range(7, 13):
    NB_from_eigs = sum(nb_polynomial(k, float(lam)) for lam in eigs)
    print(f"  k={k:>2}: N_B_{k} = {NB_from_eigs:>10.1f} = {round(NB_from_eigs)}")

# ============================================================================
# TEST 4: BH's |p|^2 at w=sqrt(2) across Delta — the 9/2 hit
# ============================================================================
print("\n" + "="*72)
print("TEST 4: |p_anti|^2 at w_hat = sqrt(2) across Delta values")
print("="*72)

w_ram = float(sqrt(2))  # Ramanujan frequency
print(f"\n  w_hat = sqrt(2) = {w_ram:.6f}")
print(f"\n  {'Delta':>8} | {'|p_anti|^2':>12} | {'*2':>10} | {'*144':>10} | {'framework':>20}")
print(f"  " + "-"*75)

for Delta_f in [1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 6.0]:
    val = bh_p_anti_sq(Delta_f, w_ram)
    val2 = val * 2
    val144 = val * 144
    # Check for framework hits
    fw = ""
    r2 = round(val2)
    if abs(val2 - r2) < 0.001 and r2 > 0:
        fw = f"{r2} = {r2}"
    r144 = round(val144)
    if abs(val144 - r144) < 0.5:
        fw += f" | *144={r144}"
    print(f"  {Delta_f:>8.1f} | {val:>12.6f} | {val2:>10.6f} | {val144:>10.3f} | {fw:>20}")

# ============================================================================
# TEST 5: BH |p|^2 * tau at w=sqrt(2), Delta=4, framework tau values
# ============================================================================
print("\n" + "="*72)
print("TEST 5: S_cl = |p|^2 * tau at w=sqrt(2), Delta=4")
print("="*72)

p_sq = bh_p_anti_sq(4, w_ram)  # = 9/2
print(f"  |p_anti|^2 = {p_sq:.6f} = 9/2")

for tname, tau in [('log(1/K)', float(log(5808))),
                   ('log(144)', float(log(144))),
                   ('log(137)', float(log(137))),
                   ('2*log(132)', 2*float(log(132))),
                   ('log(240)', float(log(240))),
                   ('log(167)', float(log(167)))]:
    S_cl = p_sq * tau
    print(f"  tau = {tname:>12} = {tau:>8.4f}:  S_cl = {S_cl:>10.4f}  /pi = {S_cl/float(pi):>8.4f}  /7 = {S_cl/7:>8.4f}")

# ============================================================================
# TEST 6: The 122 coefficient — what is it in BH language?
# ============================================================================
print("\n" + "="*72)
print("TEST 6: The leading-log coefficient 122")
print("="*72)

# Gamma_eff = -z + log P(z) + 122 * log(z)
# The 122 controls the leading-log divergence at z -> 0
# 122 = alpha_bb - H = 137 - 15
# 122 = sigma_1 * sigma_3 + 1 - H = 136 + 1 - 15
# 122 = 2 * 61

print(f"  122 = 137 - 15 = alpha_bb - H_167")
print(f"  122 = 2 * 61")
print(f"  122 = {sigma_1*34 + 1 - H_167} = sigma_1*sigma_3 + 1 - H")

# In BH language: the effective number of PROPAGATING degrees of freedom
# at the saddle. Total = 15 modes. Remove H = 15 from bare count 137:
# 137 - 15 = 122 propagating DOFs in the log channel.

# Check: does 122 appear in BH's formulas?
# BH eq. (55): S_cl = |p|^2 * log(z_F/z_H) — the coefficient of log is |p|^2
# At Delta=4, w=sqrt(2): |p|^2 = 9/2
# 122 / (9/2) = 244/9 = 27.111...
# 122 / 15 = 8.133...
# Not clean.

# But: 122 * 2 = 244 = dim(E_8) - sigma_1 (from Ch 7 §7.2.5)
print(f"  122 * 2 = 244 = 248 - 4 = dim(E_8) - sigma_1")
print(f"  122 / 2 = 61 (prime)")
print(f"  122 + 15 = 137 = alpha^-1 backbone")
print(f"  122 + 22 = 144 = NB_6 (where 22 = 2*beta_0 = 2*11)")

# Actually the deepest reading: at the saddle, the effective action has
# 122 = (alpha_bb - H) log-modes because the H = 15 Brandt modes are
# the POLES of log P(z), and the remaining 122 of the 137 cavity modes
# propagate through the log channel. 122 is the PROPAGATING cavity count.

print(f"\n  Reading: 122 = propagating cavity modes = backbone - graph dimension")
print(f"  = 137 - 15 = (NB_6 - b) - H(167)")

print("\nScript 159 complete.")
