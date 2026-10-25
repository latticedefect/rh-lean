"""
The inter-plane Banach polynomial for quark masses.
2026-06-25

The g-2 Banach eq: q P_p'(q) + mu q P_p(q) - (144 + delta) P_p(q) = 0
with P_p(q) = det(I - q B_2(p)), degree H(p)+1.

For QUARKS: restrict P to the inter-plane sector.
The inter-plane coupling matrix M1 has eigenvalues {11, -4, -6}.
Its characteristic polynomial P_M1(q) = det(I - q M1) is degree 3.
The Banach polynomial on M1 should be degree 4 (= 3 + 1).

Does this degree-4 polynomial have roots at quark mass ratios?
"""

import math
from sage.all import *

phi_f = (1 + math.sqrt(5)) / 2
m_e = 0.51099895

B = BrandtModule(167).hecke_matrix(2)

planes = {'R': [1, 4, 7, 10], 'G': [2, 3, 5, 13], 'B': [6, 8, 9, 14]}
plane_names = ['R', 'G', 'B']

# Build M1 (the 3x3 inter-plane coupling matrix)
M1 = matrix(QQ, 3, 3)
for i, p1 in enumerate(plane_names):
    for j, p2 in enumerate(plane_names):
        total = 0
        for vi in planes[p1]:
            for vj in planes[p2]:
                total += B[vi, vj]
        M1[i, j] = total

print("=" * 72)
print("§1. THE INTER-PLANE COUPLING MATRIX M1")
print("=" * 72)
print(f"\n  M1 =\n{M1}")
print(f"  eigenvalues: {sorted([int(e) for e in M1.eigenvalues()], reverse=True)}")
print(f"  trace = {M1.trace()}, det = {M1.det()}")

# The reversed characteristic polynomial P_M1(q) = det(I - q M1)
R = PolynomialRing(QQ, 'q')
q = R.gen()
I3 = matrix.identity(QQ, 3)
P_M1 = (I3 - q * M1).det()
P_M1_poly = R(P_M1)

print(f"\n  P_M1(q) = det(I - q·M1) = {P_M1_poly}")
print(f"  degree = {P_M1_poly.degree()}")

# Its derivative
P_M1_prime = P_M1_poly.derivative()
print(f"  P_M1'(q) = {P_M1_prime}")

# ─── §2. The partition function Z_M1(q) ─────────────────────────────────

print("\n" + "=" * 72)
print("§2. THE INTER-PLANE PARTITION FUNCTION")
print("=" * 72)

# Z_M1(q) = sum 1/(1 - q lambda_i) for the 3 eigenvalues
M1_eigs = [11, -4, -6]  # exact integers
print(f"\n  M1 eigenvalues: {M1_eigs}")

# Z_M1(q) = 3 - q P'(q)/P(q)
# Verify at a test point
q_test = 0.01
Z_direct = sum(1.0 / (1 - q_test * lam) for lam in M1_eigs)
Z_formula = 3 - q_test * float(P_M1_prime(q_test)) / float(P_M1_poly(q_test))
print(f"  Z_M1(0.01) direct = {Z_direct:.8f}")
print(f"  Z_M1(0.01) via P  = {Z_formula:.8f}")
print(f"  match: {abs(Z_direct - Z_formula) < 1e-10}")

# ─── §3. The Banach polynomial for quarks ────────────────────────────────

print("\n" + "=" * 72)
print("§3. THE INTER-PLANE BANACH POLYNOMIAL")
print("=" * 72)

# Following the g-2 derivation (§7.5.5):
# q P'(q) + mu q P(q) - C P(q) = 0
#
# For g-2: C = 144 + delta, mu = 288*pi/alpha
#
# For quarks: what are C and mu?
# The inter-plane cavity is 32 = 2*sigma1^2 (not 144)
# The inter-plane has 3 modes (not 15)
# mu should be related to the quark's coupling, not the Schwinger coupling

# Let's try different C values and see what roots emerge

alpha_inv = 137.036
alpha = 1.0 / alpha_inv
mu_schwinger = 288 * math.pi / alpha  # the lepton/g-2 coupling

print(f"\n  Schwinger coupling mu = 288*pi/alpha = {mu_schwinger:.4f}")

# The inter-plane Banach polynomial:
# q P_M1'(q) + mu q P_M1(q) - C P_M1(q) = 0
# This is degree 3+1 = 4

# Try C = 32 (single-plane cavity), C = 144 (full cavity), C = 11 (dominant eigenvalue)
for C_name, C_val in [("32 (plane cavity)", 32),
                       ("144 (full cavity)", 144),
                       ("11 (beta_0)", 11),
                       ("4 (sigma_1)", 4),
                       ("1 (trace M1)", 1)]:

    # Build the polynomial: q P' + mu q P - C P
    banach_poly = q * P_M1_prime + mu_schwinger * q * P_M1_poly - C_val * P_M1_poly

    # Find real roots
    try:
        roots = banach_poly.roots(RR)
        real_roots = sorted([(float(r), m) for r, m in roots], key=lambda x: abs(x[0]))
    except:
        real_roots = []

    print(f"\n  C = {C_name}:")
    print(f"    polynomial degree = {banach_poly.degree()}")
    if real_roots:
        for r, m in real_roots:
            mass = r * m_e if r > 0 else abs(r) * m_e
            depth = math.log(abs(r)) / math.log(phi_f) if abs(r) > 0.001 else 0
            print(f"    root q = {r:.6f}  (mass {mass:.3f} MeV, phi-depth {depth:.3f})")
    else:
        # Use numerical root finding
        f_banach = lambda x: float(banach_poly(x))
        print(f"    (numerical search)")
        for x0 in [0.001, 0.01, 0.1, 1.0, -0.01, -0.1]:
            try:
                from scipy.optimize import brentq
                # Can't use scipy in sage easily, use sage's own
                pass
            except:
                pass

# ─── §4. Try the FULL B₂(167) Banach polynomial for quarks ──────────────

print("\n" + "=" * 72)
print("§4. FULL B₂(167) BANACH POLYNOMIAL — what are ALL the roots?")
print("=" * 72)

# P_167(q) = det(I - q B₂(167)), degree 15
P_167 = (matrix.identity(QQ, 15) - q * B).det()
P_167_poly = R(P_167)
P_167_prime = P_167_poly.derivative()

print(f"  P_167(q) degree = {P_167_poly.degree()}")

# The Banach polynomial: q P' + mu q P - 144 P = 0, degree 16
banach_full = q * P_167_prime + mu_schwinger * q * P_167_poly - 144 * P_167_poly

print(f"  Banach polynomial degree = {banach_full.degree()}")

# Find all real roots
roots_full = banach_full.roots(RR)
print(f"  Number of real roots: {len(roots_full)}")

pdg = [('u', 2.16), ('d', 4.67), ('s', 93.4), ('c', 1275), ('b', 4180), ('t', 172570)]

print(f"\n  Real roots and mass candidates:")
for r, m in sorted(roots_full, key=lambda x: abs(float(x[0]))):
    r_val = float(r)
    if abs(r_val) > 1e-15:
        mass = abs(r_val) * m_e
        depth = math.log(abs(r_val)) / math.log(phi_f) if abs(r_val) > 0.001 else 0

        # Check against quarks
        match = ""
        for qn, qm in pdg:
            if abs(mass - qm) / qm < 0.2:
                match = f" ← {qn} ({abs(mass-qm)/qm*100:.1f}%)"

        # Check against alpha/(2pi)
        a_schwinger = alpha / (2 * math.pi)
        if abs(r_val - a_schwinger) / a_schwinger < 0.01:
            match = f" ← alpha/(2pi) = a_e"

        print(f"    q = {r_val:+.8e}  mass = {mass:.4f} MeV  depth = {depth:.3f}{match}")

# ─── §5. Different mu for the quark sector ───────────────────────────────

print("\n" + "=" * 72)
print("§5. QUARK-SECTOR mu — the strong Schwinger coupling")
print("=" * 72)

# For quarks, the coupling isn't alpha but alpha_s
# mu_strong = 2 * 72 * pi / alpha_s where 72 = Tr(B_3^2) = alpha_s^{-2}
# or: mu_quark = 2 * 32 * pi / alpha (using the plane cavity 32 instead of 144)

alpha_s = 1.0 / math.sqrt(72)

for mu_name, mu_val in [
    ("Schwinger (288*pi/alpha)", mu_schwinger),
    ("plane (64*pi/alpha)", 64 * math.pi / alpha),
    ("strong (144*pi/alpha_s)", 144 * math.pi / alpha_s),
    ("strong-plane (32*2*pi/alpha_s)", 32 * 2 * math.pi / alpha_s),
]:
    banach_q = q * P_167_prime + mu_val * q * P_167_poly - 144 * P_167_poly
    roots_q = banach_q.roots(RR)

    # Find the smallest positive root (the quark candidate)
    pos_roots = sorted([float(r) for r, m in roots_q if float(r) > 0])
    if pos_roots:
        smallest = pos_roots[0]
        mass_smallest = smallest * m_e
        print(f"\n  mu = {mu_name}:")
        print(f"    smallest positive root: q = {smallest:.8e}")
        print(f"    mass = {mass_smallest:.4f} MeV")
        for qn, qm in pdg:
            if abs(mass_smallest - qm) / qm < 0.5:
                print(f"    → near {qn} quark ({qm} MeV, {abs(mass_smallest-qm)/qm*100:.1f}%)")

print("\n\nDONE")
