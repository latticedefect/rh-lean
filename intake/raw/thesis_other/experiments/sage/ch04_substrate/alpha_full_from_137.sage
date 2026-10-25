#!/usr/bin/env sage
"""
Full alpha derivation on B_2(137) — the Fibonacci prime index route.

If 137 is the backbone, can we run the FULL Banach iteration on B_2(137)
to get 15 digits of alpha^{-1}?

alpha^{-1} = backbone + Tr[B(beta*I - B)^{-1}] + delta

At level 167: backbone = NB_6(167) - 7 = 144 - 7 = 137
At level 137: backbone = NB_6(137) - ? = ???

Or: use 137 as the backbone directly and compute the resolvent on B_2(137).
"""

from sage.all import *

print("=== FULL ALPHA ON B_2(137) ===\n")

B137 = BrandtModule(137)
d = B137.dimension()
T2 = B137.hecke_matrix(2)
print(f"dim B_2(137) = {d}")
print(f"Eigenvalues: {sorted([float(e) for e in T2.eigenvalues()], reverse=True)}")

# The resolvent: Tr[B(beta*I - B)^{-1}] at beta = 137
beta = RealField(200)(137)
B_mat = matrix(RealField(200), T2)
I_mat = matrix.identity(RealField(200), d)

resolvent_mat = B_mat * (beta * I_mat - B_mat)^(-1)
resolvent_137 = float(resolvent_mat.trace())
print(f"\nResolvent Tr[B(137*I - B)^(-1)] on B_2(137) = {resolvent_137:.15f}")

# Compare with resolvent on B_2(167)
B167 = BrandtModule(167)
T2_167 = B167.hecke_matrix(2)
B167_mat = matrix(RealField(200), T2_167)
I167 = matrix.identity(RealField(200), 15)
resolvent_167 = float((B167_mat * (beta * I167 - B167_mat)^(-1)).trace())
print(f"Resolvent Tr[B(137*I - B)^(-1)] on B_2(167) = {resolvent_167:.15f}")

# Banach iteration on B_2(137)
print("\n=== BANACH ITERATION ON B_2(137) ===")
beta_n = RealField(400)(137.0)
for i in range(10):
    B_rr = matrix(RealField(400), T2)
    I_rr = matrix.identity(RealField(400), d)
    res = (B_rr * (beta_n * I_rr - B_rr).inverse()).trace()
    beta_new = RealField(400)(137) + res
    print(f"  iter {i}: beta = {float(beta_new):.15f}")
    if abs(float(beta_new - beta_n)) < 1e-20:
        break
    beta_n = beta_new

print(f"\nFixed point on B_2(137): {float(beta_n):.15f}")

# Same on B_2(167) for comparison
print("\n=== BANACH ITERATION ON B_2(167) ===")
beta_n = RealField(400)(137.0)
for i in range(10):
    B_rr = matrix(RealField(400), T2_167)
    I_rr = matrix.identity(RealField(400), 15)
    res = (B_rr * (beta_n * I_rr - B_rr).inverse()).trace()
    beta_new = RealField(400)(137) + res
    print(f"  iter {i}: beta = {float(beta_new):.15f}")
    if abs(float(beta_new - beta_n)) < 1e-20:
        break
    beta_n = beta_new

print(f"\nFixed point on B_2(167): {float(beta_n):.15f}")
print(f"CODATA alpha^(-1):       137.035999084000")

print("\nDONE")
