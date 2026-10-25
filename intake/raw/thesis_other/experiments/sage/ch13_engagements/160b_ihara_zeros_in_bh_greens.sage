#!/usr/bin/env sage
# 160b_ihara_zeros_in_bh_greens.sage
#
# CORRECTED pole test. Script 160 tested the wrong dictionary (eigenvalues
# as BH frequencies). The RIGHT dictionary is:
#
#   Ihara zero u_j  →  s_j via u = q^{-s}  →  BH frequency ω_j = 2·Im(s_j)
#
# The 30 Ihara zeros of det(I - Bu + qu²I) on B₂(167) are:
#   - 28 cuspidal on |u| = 1/√2 (the Ramanujan circle)
#   - 2 photon at |u| = 1 and |u| = 1/2
#
# Each u_j gives s_j = -log(u_j)/log(q), and BH's frequency ω_j = 2·Im(s_j).
# TEST: evaluate BH's G^{int}(ω_j) at these Ihara-derived frequencies.
# If BH's Green's function is singular (or has special structure) at
# exactly these frequencies, the Ihara zeros ARE BH's resonances.

from sage.all import *

CC = ComplexField(100)
RR100 = RealField(100)
euler_g = RR100('0.5772156649015328606065120900824024310421593359')

p = Integer(167); q = Integer(2)
BM = BrandtModule(p)
B = BM.hecke_matrix(q)
n = B.nrows()

print("="*72)
print("160b: Ihara zeros → BH frequencies via u = q^{-s}")
print("="*72)

# ============================================================================
# STEP 1: Compute all 30 Ihara zeros
# ============================================================================
R = PolynomialRing(QQ, 'u')
u_var = R.gen()
I_mat = matrix.identity(R, n)
B_poly = matrix(R, n, n, lambda i,j: R(B[i,j]))
M_poly = I_mat - B_poly * u_var + q * I_mat * u_var**2
det_poly = M_poly.det()

roots = det_poly.roots(CC, multiplicities=False)
print(f"\nIhara polynomial: degree {det_poly.degree()}, {len(roots)} roots")

# Classify roots
ramanujan_target = float(1/sqrt(CC(q)))
cuspidal_roots = []
photon_roots = []
for r in roots:
    ar = float(abs(r))
    if abs(ar - ramanujan_target) < 1e-6:
        cuspidal_roots.append(r)
    else:
        photon_roots.append(r)

print(f"Cuspidal (|u|=1/√2): {len(cuspidal_roots)}")
print(f"Photon (|u|≠1/√2): {len(photon_roots)}")

# ============================================================================
# STEP 2: Map each Ihara zero to s via u = q^{-s} = 2^{-s}
# ============================================================================
print("\n" + "="*72)
print("STEP 2: Ihara zeros → s-values via s = -log(u)/log(q)")
print("="*72)

log_q = CC(log(CC(q)))

ihara_s_values = []
for r in sorted(roots, key=lambda x: float(x.argument())):
    s = -CC(log(r)) / log_q
    re_s = float(s.real())
    im_s = float(s.imag())
    ar = float(abs(r))
    ihara_s_values.append((r, s, re_s, im_s, ar))

print(f"\n{'|u|':>8} | {'arg(u)°':>8} | {'Re(s)':>10} | {'Im(s)':>10} | {'ω=2Im(s)':>10} | {'type':>10}")
print("-"*70)

for u_val, s_val, re_s, im_s, ar in ihara_s_values:
    utype = "CUSPIDAL" if abs(ar - ramanujan_target) < 1e-6 else "PHOTON"
    omega_bh = 2 * im_s
    print(f"{ar:>8.5f} | {float(u_val.argument())*180/float(pi):>8.2f} | {re_s:>10.6f} | {im_s:>10.6f} | {omega_bh:>10.6f} | {utype:>10}")

# ============================================================================
# STEP 3: Check Re(s) = 1/2 for cuspidal zeros
# ============================================================================
print("\n" + "="*72)
print("STEP 3: Graph-RH check — Re(s) = 1/2 for cuspidal zeros")
print("="*72)

re_s_cuspidal = [re_s for _, _, re_s, _, ar in ihara_s_values
                 if abs(ar - ramanujan_target) < 1e-6]
print(f"  All cuspidal Re(s) values: {[round(r,8) for r in re_s_cuspidal]}")
print(f"  All = 1/2? {all(abs(r - 0.5) < 1e-6 for r in re_s_cuspidal)}")

# ============================================================================
# STEP 4: Evaluate BH's G^{int} at the BH frequencies ω = 2·Im(s)
# ============================================================================
print("\n" + "="*72)
print("STEP 4: BH's G^{int} at Ihara-derived frequencies ω = 2·Im(s)")
print("="*72)

def inv_G_int(Delta, w_hat, tau):
    z = CC(Delta + CC(0, w_hat)) / 2
    psi_val = CC(psi(z))
    coth_arg = CC(0, 1) * CC.pi() * (CC(w_hat) + CC(0, Delta)) / 2
    try:
        coth_val = cosh(coth_arg) / sinh(coth_arg)
    except:
        return CC(float('inf'))
    return CC(tau) - CC(euler_g) - psi_val.real() - CC(0,1) * CC.pi() / 2 * coth_val

tau = float(log(144))

# Get unique omega values from cuspidal zeros (they come in conjugate pairs)
cuspidal_omegas = sorted(set([round(2*im_s, 8)
                              for _, _, _, im_s, ar in ihara_s_values
                              if abs(ar - ramanujan_target) < 1e-6 and abs(im_s) > 1e-6]))

print(f"\n  {len(cuspidal_omegas)} distinct cuspidal BH frequencies ω = 2·Im(s):")
print(f"\n{'ω':>12} | {'|1/G| Δ=2':>12} | {'|G| Δ=2':>12} | {'|1/G| Δ=4':>12} | {'|G| Δ=4':>12} | {'nearest λ':>10}")
print("-"*80)

# Also get eigenvalues for comparison
eigs = sorted([float(e) for e in B.eigenvalues()])

for omega in cuspidal_omegas:
    inv_g2 = inv_G_int(2, omega, tau)
    inv_g4 = inv_G_int(4, omega, tau)
    abs_inv2 = float(abs(inv_g2))
    abs_inv4 = float(abs(inv_g4))
    g2 = 1/abs_inv2 if abs_inv2 > 1e-30 else float('inf')
    g4 = 1/abs_inv4 if abs_inv4 > 1e-30 else float('inf')

    # Nearest eigenvalue
    dists = [(abs(omega - e), e) for e in eigs]
    dists.sort()
    nearest = dists[0][1]

    print(f"{omega:>12.6f} | {abs_inv2:>12.6f} | {g2:>12.6f} | {abs_inv4:>12.6f} | {g4:>12.6f} | {nearest:>10.6f}")

# ============================================================================
# STEP 5: The Ihara omega values vs the eigenvalues — the map
# ============================================================================
print("\n" + "="*72)
print("STEP 5: Comparing Ihara ω values to Brandt eigenvalues")
print("="*72)

print(f"\n  Brandt eigenvalues (15): {[round(e,4) for e in eigs]}")
print(f"\n  Ihara cuspidal ω = 2·Im(s) ({len(cuspidal_omegas)} distinct):")
print(f"  {[round(o,4) for o in cuspidal_omegas]}")

# The Ihara zeros come in conjugate pairs, so Im(s) comes in ±pairs
# Each PAIR of Ihara zeros maps to one eigenvalue via:
#   qu² - λu + 1 = 0, i.e., λ = q·u + 1/u
# So from u = q^{-s} = 2^{-(1/2 + it)}, we get:
#   λ = 2·u + 1/u = 2·2^{-(1/2+it)} + 2^{(1/2+it)}
#     = 2^{1/2-it} + 2^{1/2+it} = 2^{1/2}(2^{-it} + 2^{it})
#     = 2√2 · cos(t·ln2)

print(f"\n  Recovery test: λ = 2√2 · cos(Im(s)·ln2)")
print(f"  {'Im(s)':>12} | {'2√2·cos(Im(s)·ln2)':>20} | {'nearest λ':>12} | {'distance':>10}")
print("-"*65)

recovered_eigs = []
for _, s_val, re_s, im_s, ar in ihara_s_values:
    if abs(ar - ramanujan_target) < 1e-6 and im_s > 0.01:
        lam_recovered = 2*sqrt(2.0) * cos(im_s * log(2.0))
        dists = [(abs(float(lam_recovered) - e), e) for e in eigs]
        dists.sort()
        match = "✓" if dists[0][0] < 1e-4 else ""
        print(f"{im_s:>12.6f} | {float(lam_recovered):>20.6f} | {dists[0][1]:>12.6f} | {dists[0][0]:>10.2e} {match}")
        recovered_eigs.append(float(lam_recovered))

# Check: do we recover ALL 14 cuspidal eigenvalues?
recovered_unique = sorted(set([round(r,4) for r in recovered_eigs]))
eigs_cuspidal = [e for e in eigs if abs(e - 3.0) > 0.01]
print(f"\n  Recovered {len(recovered_unique)} distinct eigenvalues from Ihara zeros")
print(f"  Expected 14 cuspidal eigenvalues")
print(f"  Match: {len(recovered_unique)} / 14")

# ============================================================================
# STEP 6: The BH frequency IS the Ihara phase, NOT the eigenvalue
# ============================================================================
print("\n" + "="*72)
print("STEP 6: The dictionary")
print("="*72)
print("""
  The map is:
    eigenvalue λ_j → Ihara u_j via qu² - λu + 1 = 0
                   → s_j = -log(u_j)/log(q), with Re(s_j) = 1/2 (cuspidal)
                   → BH frequency ω_j = 2·Im(s_j)

  So ω_j = 2·Im(s_j) = 2·Im(-log(u_j)/log(2))

  And λ_j = 2√2 · cos(Im(s_j)·ln2) = 2√q · cos(ω_j·ln(q)/2)

  The BH frequency ω and the Brandt eigenvalue λ are related by:
    λ = 2√q · cos(ω·ln(q)/2)

  This is the Ramanujan parameterization: λ = 2√q · cos(θ) where
  θ = Im(s)·ln(q) = ω·ln(q)/2 is the Ihara phase angle.
""")

print("Script 160b complete.")
