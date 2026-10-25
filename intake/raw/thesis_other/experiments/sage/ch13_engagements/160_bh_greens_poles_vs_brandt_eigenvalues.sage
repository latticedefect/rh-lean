#!/usr/bin/env sage
# 160_bh_greens_poles_vs_brandt_eigenvalues.sage
#
# THE SHARPEST TEST: Do the poles of BH's interior Green's function G^{F+}
# (eq. 94), as a function of frequency omega, land on the Brandt eigenvalues
# of B_2(167)?
#
# If yes: BH's continuum Green's function HAS B_2(167) as its pole structure.
# Same operator in two bases — continuum (BH) and discrete (framework).
#
# BH eq. (94): 1/G^{F+}_omega = log(z_F/z_H) - gamma_E
#   - Re psi((Delta + i w_hat)/2) - (i pi/2) coth(pi(w_hat + i Delta)/2)
#
# Poles of G^{F+} are zeros of 1/G^{F+}, i.e., where the RHS vanishes.
# We scan w_hat (= omega * z_H) and look for sign changes / zeros of
# the real and imaginary parts of 1/G.
#
# Framework's resolvent Tr[B/(beta*I - B)] = sum_j lambda_j/(beta - lambda_j)
# has poles at lambda_j = eigenvalues of B_2(167).
#
# The test: at what w_hat values does BH's 1/G^{F+} vanish, and do those
# w_hat values equal (or map to) the Brandt eigenvalues?

from sage.all import *

CC = ComplexField(100)
RR100 = RealField(100)
euler_g = RR100('0.5772156649015328606065120900824024310421593359')

# Framework data
BM = BrandtModule(167)
B = BM.hecke_matrix(2)
eigs = sorted([float(e) for e in B.eigenvalues()])
print(f"15 Brandt eigenvalues: {[round(e,6) for e in eigs]}")

# ============================================================================
# BH's 1/G^{F+} as a function of w_hat at fixed Delta and tau
# ============================================================================

def inv_G_int(Delta, w_hat, tau):
    """
    BH eq. 94: 1/G^{F+}_omega.
    Returns complex value; poles of G are where this = 0.
    """
    z = CC(Delta + CC(0, w_hat)) / 2
    psi_val = CC(psi(z))
    coth_arg = CC(0, 1) * CC.pi() * (CC(w_hat) + CC(0, Delta)) / 2
    try:
        coth_val = cosh(coth_arg) / sinh(coth_arg)
    except:
        return CC(float('inf'))
    return CC(tau) - CC(euler_g) - psi_val.real() - CC(0,1) * CC.pi() / 2 * coth_val

# ============================================================================
# TEST 1: Scan for zeros of |1/G| as function of w_hat
# ============================================================================
print("\n" + "="*72)
print("TEST 1: Zeros of 1/G^{F+} at Delta=2, tau=log(144)")
print("="*72)

tau = float(log(144))
Delta = 2

# Fine scan
N_scan = 10000
w_min, w_max = -4.0, 4.0
w_vals = [w_min + (w_max - w_min) * i / N_scan for i in range(N_scan + 1)]

inv_G_vals = []
for w in w_vals:
    try:
        val = inv_G_int(Delta, w, tau)
        inv_G_vals.append((w, float(val.real()), float(val.imag()), float(abs(val))))
    except:
        inv_G_vals.append((w, float('nan'), float('nan'), float('nan')))

# Find local minima of |1/G|
print(f"\n  Scanning w_hat in [{w_min}, {w_max}] with {N_scan} points")
print(f"  Delta = {Delta}, tau = log(144) = {tau:.4f}")

minima = []
for i in range(1, len(inv_G_vals) - 1):
    w, re, im, ab = inv_G_vals[i]
    _, _, _, ab_prev = inv_G_vals[i-1]
    _, _, _, ab_next = inv_G_vals[i+1]
    if ab < ab_prev and ab < ab_next and ab < 0.5:
        minima.append((w, re, im, ab))

print(f"\n  Found {len(minima)} local minima of |1/G^{{F+}}| < 0.5:")
print(f"  {'w_hat':>10} | {'Re(1/G)':>12} | {'Im(1/G)':>12} | {'|1/G|':>10} | {'nearest eigenvalue':>18} | {'distance':>10}")
print(f"  " + "-"*90)

for w, re, im, ab in minima:
    # Find nearest Brandt eigenvalue
    dists = [(abs(w - e), e) for e in eigs]
    dists.sort()
    nearest_e = dists[0][1]
    dist = dists[0][0]
    marker = " *** MATCH" if dist < 0.05 else ""
    print(f"  {w:>10.6f} | {re:>12.6f} | {im:>12.6f} | {ab:>10.6f} | {nearest_e:>18.6f} | {dist:>10.6f}{marker}")

# ============================================================================
# TEST 2: Evaluate 1/G^{F+} DIRECTLY at Brandt eigenvalues
# ============================================================================
print("\n" + "="*72)
print("TEST 2: |1/G^{F+}| evaluated AT each Brandt eigenvalue")
print("="*72)

print(f"\n  If eigenvalues are poles, |1/G| should be SMALL at w_hat = lambda_j")
print(f"\n  {'eigenvalue':>12} | {'|1/G| at Δ=2':>14} | {'|1/G| at Δ=3':>14} | {'|1/G| at Δ=4':>14}")
print(f"  " + "-"*65)

for lam in eigs:
    vals = []
    for D in [2, 3, 4]:
        try:
            val = inv_G_int(D, lam, tau)
            vals.append(float(abs(val)))
        except:
            vals.append(float('nan'))
    print(f"  {lam:>12.6f} | {vals[0]:>14.6f} | {vals[1]:>14.6f} | {vals[2]:>14.6f}")

# ============================================================================
# TEST 3: Try different tau values — does the pole structure change?
# ============================================================================
print("\n" + "="*72)
print("TEST 3: |1/G| at eigenvalues across different tau")
print("="*72)

taus = {
    'log(12)': float(log(12)),
    'log(144)': float(log(144)),
    'log(137)': float(log(137)),
    'log(1/K)': float(log(5808)),
    '2*log(132)': 2*float(log(132)),
}

# Just test at eigenvalue = 3 (Eisenstein) and eigenvalue = 0.618 (orbit-a)
test_eigs = [3.0, float((sqrt(5)-1)/2), eigs[0]]  # Eisenstein, orbit-a+, smallest

for lam in test_eigs:
    print(f"\n  lambda = {lam:.6f}:")
    for tname, t in taus.items():
        try:
            val = inv_G_int(2, lam, t)
            print(f"    tau = {tname:>12} = {t:.4f}: |1/G| = {float(abs(val)):.6f}")
        except:
            print(f"    tau = {tname:>12}: ERROR")

# ============================================================================
# TEST 4: The DIGAMMA poles — where does psi((Delta+iw)/2) diverge?
# ============================================================================
print("\n" + "="*72)
print("TEST 4: Digamma psi((Delta+iw)/2) poles")
print("="*72)

# psi(z) has poles at z = 0, -1, -2, -3, ...
# So psi((Delta+iw)/2) diverges when (Delta+iw)/2 = -n for n = 0,1,2,...
# i.e., when w = i(2n + Delta) — IMAGINARY frequencies!
# For REAL w, psi((Delta+iw)/2) has NO poles.
#
# So the poles of G^{F+} come from 1/G = 0, not from psi diverging.

print("  psi((Delta+iw)/2) poles are at w = i*(2n + Delta) for n = 0,1,2,...")
print("  These are IMAGINARY — for real w_hat, psi has no poles.")
print("  So G^{F+} poles (for real w) come from 1/G = 0 (balance condition).")
print("  The balance: tau = gamma_E + Re psi((D+iw)/2) + (pi/2)Im coth(...)")

# ============================================================================
# TEST 5: The REAL part of 1/G alone — where does it vanish?
# ============================================================================
print("\n" + "="*72)
print("TEST 5: Re(1/G) = 0 curves at Delta=2, tau=log(144)")
print("="*72)

# 1/G = tau - gamma - Re psi - (ipi/2)*coth(...)
# Real part: tau - gamma - Re psi((D+iw)/2) - (pi/2) * Im(coth(...))
# This must vanish for a pole.

re_zeros = []
for i in range(len(inv_G_vals) - 1):
    w1, re1, _, _ = inv_G_vals[i]
    w2, re2, _, _ = inv_G_vals[i+1]
    if re1 * re2 < 0:  # sign change
        # Linear interpolation
        w_zero = w1 - re1 * (w2 - w1) / (re2 - re1)
        re_zeros.append(w_zero)

print(f"  Re(1/G) sign changes at w_hat = {[round(w,4) for w in re_zeros]}")
print(f"  Number of Re-zeros in [{w_min}, {w_max}]: {len(re_zeros)}")

# Compare to eigenvalues
if re_zeros:
    print(f"\n  Comparison to Brandt eigenvalues:")
    for wz in re_zeros:
        dists = [(abs(wz - e), e) for e in eigs]
        dists.sort()
        print(f"    Re(1/G)=0 at w={wz:.6f}, nearest eigenvalue={dists[0][1]:.6f}, distance={dists[0][0]:.6f}")

# ============================================================================
# TEST 6: What IS the relationship between w_hat and eigenvalues?
# ============================================================================
print("\n" + "="*72)
print("TEST 6: The Ihara substitution u = q^{-s} = 2^{-s}")
print("="*72)

# The Ihara zeta connects eigenvalues to s via:
#   u = q^{-s} = 2^{-s}
# Each eigenvalue lambda gives Ihara roots u satisfying:
#   q*u^2 - lambda*u + 1 = 0  =>  u = (lambda +/- sqrt(lambda^2 - 4q)) / (2q)
# For cuspidal (|lambda| < 2sqrt(q)): u = e^{+/-i*theta} / sqrt(q)
#   where cos(theta) = lambda / (2*sqrt(q))
#
# BH's frequency is w_hat = omega * z_H. The dictionary MIGHT be:
#   w_hat = 2*Im(s) where u = 2^{-s}, or
#   w_hat = theta (the Ihara phase), or
#   w_hat = lambda directly

print("  Ihara phases theta_j = arccos(lambda_j / (2*sqrt(2))):")
print(f"  {'eigenvalue':>12} | {'lambda/(2sqrt2)':>15} | {'theta (deg)':>12} | {'theta/pi':>10}")
print(f"  " + "-"*60)

for lam in eigs:
    ratio = lam / (2*sqrt(2.0))
    if abs(ratio) <= 1:
        theta = float(acos(ratio))
        print(f"  {lam:>12.6f} | {ratio:>15.6f} | {theta*180/float(pi):>12.4f} | {theta/float(pi):>10.6f}")
    else:
        print(f"  {lam:>12.6f} | {ratio:>15.6f} | {'(real u)':>12} | {'—':>10}")

# ============================================================================
# TEST 7: BH's coth structure at Ihara phases
# ============================================================================
print("\n" + "="*72)
print("TEST 7: 1/G evaluated at w_hat = Ihara phase theta_j")
print("="*72)

print(f"  Does using theta_j (not lambda_j) as w_hat give small |1/G|?")
print(f"\n  {'eigenvalue':>12} | {'theta':>10} | {'|1/G| at w=theta':>16} | {'|1/G| at w=lambda':>16}")
print(f"  " + "-"*65)

for lam in eigs:
    ratio = lam / (2*sqrt(2.0))
    if abs(ratio) <= 1:
        theta = float(acos(ratio))
        try:
            val_theta = float(abs(inv_G_int(2, theta, tau)))
        except:
            val_theta = float('nan')
        try:
            val_lam = float(abs(inv_G_int(2, lam, tau)))
        except:
            val_lam = float('nan')
        print(f"  {lam:>12.6f} | {theta:>10.6f} | {val_theta:>16.6f} | {val_lam:>16.6f}")

print("\n" + "="*72)
print("SUMMARY")
print("="*72)
print("""
The key question: does BH's continuum G^{F+} have the same pole structure
as the framework's discrete resolvent?

The resolvent Tr[B/(beta*I - B)] has poles at lambda_j (eigenvalues).
BH's G^{F+}(w) has poles where 1/G = 0, i.e., where the balance
  tau = gamma_E + Re psi((Delta+iw)/2) + (pi/2)*Im coth(...)
holds.

The dictionary between w_hat (BH's frequency) and lambda (framework's
eigenvalue) is the open question. Three candidates tested:
  (a) w_hat = lambda_j directly
  (b) w_hat = theta_j = arccos(lambda_j / (2*sqrt(q))) [Ihara phase]
  (c) w_hat = ln(p) for framework primes [already tested in 151, fails]

The test results above show which (if any) gives small |1/G| at the
eigenvalue locations.
""")

print("Script 160 complete.")
