#!/usr/bin/env sage
# 002_graph_rh.sage
# Chapter 14 — Graph-RH at level 167: all cuspidal Ihara zeros on |u| = 1/sqrt(q).
# Pure verification. No physics.

from sage.all import *

p = 167
q = 2

print("="*72)
print(f"RECEIPT 002: Graph-RH at p = {p}")
print("="*72)

BM = BrandtModule(p)
B = BM.hecke_matrix(q)
H = B.nrows()

# 1. Eigenvalues
eigs = sorted([float(e) for e in B.eigenvalues()])
eis_eig = float(q + 1)
cusp_eigs = [e for e in eigs if abs(e - eis_eig) > 0.01]

print(f"\n1. SPECTRAL DATA")
print(f"   {H} eigenvalues total, {len(cusp_eigs)} cuspidal, 1 Eisenstein")

# 2. Ihara zeros from each cuspidal eigenvalue
print(f"\n2. IHARA ZEROS (cuspidal sector)")
print(f"   For each cuspidal lambda, solve q*u^2 - lambda*u + 1 = 0")
print(f"   Graph-RH: all |u| = 1/sqrt(q) = {1/float(sqrt(q)):.10f}")
print(f"   Equivalently: Re(s) = 1/2 under u = q^(-s)")
print()

all_on_circle = True
for i, lam in enumerate(cusp_eigs):
    disc = lam**2 - 4*q
    if disc < 0:
        # Complex conjugate pair
        re_u = lam / (2*q)
        im_u = float(sqrt(-disc)) / (2*q)
        u_mod = float(sqrt(re_u**2 + im_u**2))
        target = 1/float(sqrt(q))
        residual = abs(u_mod - target)

        # Compute Re(s) from u = q^(-s)
        # |u| = q^(-Re(s)) => Re(s) = -log|u|/log(q)
        re_s = -float(log(u_mod)) / float(log(q))

        on_circle = residual < 1e-14
        status = "ON CIRCLE" if on_circle else "OFF CIRCLE"
        print(f"   cusp_{i+1:2d}: lambda = {lam:+.10f}, "
              f"|u| = {u_mod:.15f}, "
              f"Re(s) = {re_s:.15f}, "
              f"residual = {residual:.2e}  [{status}]")
        if not on_circle:
            all_on_circle = False
    else:
        # Real roots (shouldn't happen for cuspidal under Deligne)
        u1 = (lam + float(sqrt(disc))) / (2*q)
        u2 = (lam - float(sqrt(disc))) / (2*q)
        print(f"   cusp_{i+1:2d}: lambda = {lam:+.10f}, "
              f"REAL roots u = {u1:.10f}, {u2:.10f}  [NOT ON CIRCLE]")
        all_on_circle = False

print(f"\n   All 14 cuspidal zeros on |u| = 1/sqrt(q): {all_on_circle}")
assert all_on_circle, "GRAPH-RH FAILED"

# 3. Eisenstein eigenvalue
print(f"\n3. EISENSTEIN EIGENVALUE")
lam_eis = eis_eig
disc_eis = lam_eis**2 - 4*q
u1_eis = (lam_eis + float(sqrt(disc_eis))) / (2*q)
u2_eis = (lam_eis - float(sqrt(disc_eis))) / (2*q)
print(f"   lambda = {lam_eis}, disc = {disc_eis}")
print(f"   u_1 = {u1_eis:.10f} (= 1)")
print(f"   u_2 = {u2_eis:.10f} (= 1/q = 1/{q})")
print(f"   |u_1| = {abs(u1_eis):.10f} != 1/sqrt(q) = {1/float(sqrt(q)):.10f}")
print(f"   The Eisenstein mode is OFF the Ramanujan circle (real, not oscillating)")

# 4. The spectral gap
print(f"\n4. SPECTRAL GAP (mass gap)")
gap = eis_eig - max(abs(e) for e in cusp_eigs)
deligne_gap = (float(sqrt(q)) - 1)**2
print(f"   Actual gap: lambda_Eis - max|lambda_cusp| = {eis_eig} - {max(abs(e) for e in cusp_eigs):.10f} = {gap:.10f}")
print(f"   Deligne lower bound: (sqrt(q) - 1)^2 = {deligne_gap:.10f}")
print(f"   Actual gap > Deligne bound: {gap > deligne_gap - 1e-12}")

# 5. Vieta product check
print(f"\n5. VIETA PRODUCT CHECK")
print(f"   For each cuspidal lambda: u_+ * u_- = 1/q = {QQ(1)/q}")
for i, lam in enumerate(cusp_eigs):
    disc = lam**2 - 4*q
    if disc < 0:
        re_u = lam / (2*q)
        im_u = float(sqrt(-disc)) / (2*q)
        product = re_u**2 + im_u**2  # |u|^2 = u_+ * u_-  for conjugate pair
        print(f"   cusp_{i+1:2d}: u_+ * u_- = {product:.15f} (should be {1/q} = {float(QQ(1)/q):.15f})")

# 6. Phase angles (Ihara phases)
print(f"\n6. IHARA PHASES theta_j = arccos(lambda_j / (2*sqrt(q)))")
for i, lam in enumerate(cusp_eigs):
    cos_theta = lam / (2*float(sqrt(q)))
    if abs(cos_theta) <= 1:
        theta = float(acos(cos_theta))
        theta_deg = theta * 180 / float(pi)
        print(f"   cusp_{i+1:2d}: theta = {theta_deg:>8.3f} deg  (lambda = {lam:+.10f})")

print(f"\n{'='*72}")
print(f"GRAPH-RH AT LEVEL 167: PROVED (Deligne 1974 + Ihara)")
print(f"All 14 cuspidal zeros on |u| = 1/sqrt(2), Re(s) = 1/2 exactly.")
print(f"{'='*72}")
