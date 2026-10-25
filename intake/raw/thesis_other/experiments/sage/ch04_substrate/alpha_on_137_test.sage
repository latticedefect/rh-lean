#!/usr/bin/env sage
"""
Can alpha be done on B_2(137)?

137 IS a Fibonacci prime index (F_137 is prime).
167 - 137 = 30 = h(E_8).
144 - 137 = 7 = b.

Question: what does B_2(137) look like? Does it carry the golden
factor? What are its walk counts? Why does the framework need 167
instead of 137?
"""

print("=== B_2(137) ===")
B137 = BrandtModule(137)
d137 = B137.dimension()
T2_137 = B137.hecke_matrix(2)

print(f"Dimension: {d137}")
print(f"137 mod 12 = {137 % 12} (need 11 for both j=0,j=1728 supersingular)")
print(f"H(137) = {d137} = Z_A? {d137 == 12}")

s1 = int(T2_137.trace())
s2 = int((T2_137^2).trace())
s3 = int((T2_137^3).trace())
s4 = int((T2_137^4).trace())

I = matrix.identity(d137)
p0=I; p1=T2_137
p2=T2_137*p1-2*p0; p3=T2_137*p2-2*p1
p4=T2_137*p3-2*p2; p5=T2_137*p4-2*p3
p6=T2_137*p5-2*p4
nb6 = int(p6.trace())

det_val = int(T2_137.det())

print(f"\nsigma_1 = {s1}")
print(f"sigma_2 = {s2}")
print(f"sigma_3 = {s3}")
print(f"sigma_4 = {s4}")
print(f"NB_6 = {nb6}")
print(f"det = {det_val}")
print(f"NB_6 - 7 = {nb6 - 7}")
print(f"NB_6 - b = {nb6 - 7} (alpha backbone at 167: 137)")

# Golden factor test
cp137 = T2_137.charpoly()
R = cp137.parent(); x = R.gen()
golden = x^2 + x - 1
q137, r137 = cp137.quo_rem(golden)
print(f"\nCharpoly: {cp137}")
print(f"Remainder mod (x^2+x-1): {r137}")
print(f"Golden factor divides? {r137 == 0}")

# Eigenvalues
evals = sorted([float(e) for e in T2_137.eigenvalues()], reverse=True)
print(f"\nEigenvalues: {[round(e,4) for e in evals]}")

phi_val = float((sqrt(5)-1)/2)
phi_hit = min(abs(e - phi_val) for e in evals)
print(f"Closest to phi: {phi_hit:.6f}")

# genus
g137 = d137 - 1  # genus = dim - 1 for prime level
print(f"\ngenus X_0(137) = {g137}")
print(f"genus = dim G_2? {g137 == 14}")

# Compare 137 vs 167 on Theorem 1.6.L conditions
print("\n=== THEOREM 1.6.L CONDITIONS ===")
print(f"C1 (p ≡ 11 mod 12): 137 mod 12 = {137%12} {'FAIL' if 137%12 != 11 else 'PASS'}")
print(f"C2 (h(-p) = 11):    h(-137) = ?")  # need quadratic field class number
print(f"C3 (golden factor):  {'PASS' if r137 == 0 else 'FAIL'}")
print(f"C5 (genus = 14):     genus = {g137} {'FAIL' if g137 != 14 else 'PASS'}")
print(f"C6 (NB_6 = 144):    NB_6 = {nb6} {'FAIL' if nb6 != 144 else 'PASS'}")

# Class number
h137 = QuadraticField(-137).class_number()
print(f"\nh(-137) = {h137}")
print(f"C2 (h(-p) = 11):    h(-137) = {h137} {'PASS' if h137 == 11 else 'FAIL'}")

# What about the Fibonacci prime index connection?
print("\n=== FIBONACCI CONNECTIONS ===")
print(f"F_12 = {fibonacci(12)} = 144 = NB_6(167) = Z_A^2")
print(f"F_12 - alpha_bb = 144 - 137 = {144-137} = b")
print(f"p_alpha - alpha_bb = 167 - 137 = {167-137} = h(E_8)")
print(f"137 is Fibonacci prime index: F_137 is prime")
print(f"167 is Fibonacci prime index? {is_prime(fibonacci(167))}")

# Carmichael exception
print(f"\nF_12 = 144 is a Carmichael exception (Wikipedia)")
print(f"The four exceptions: F_1=1, F_2=1, F_6=8, F_12=144")
print(f"F_6 = 8 = rank(E_8), F_12 = 144 = NB_6")

print("\nDONE")
