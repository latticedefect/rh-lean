#!/usr/bin/env sage
"""
Can alpha^{-1} = 137 be derived from the Fibonacci prime structure
WITHOUT going through B_2(167)?

Route: Ljunggren-Cohn + Deligne/Hashimoto → 137

1. Ljunggren-Cohn theorem: the only nontrivial square Fibonacci numbers
   are F_0=0, F_1=1, F_12=144. So NB_6 = Z_A^2 = 144 = F_12 is FORCED
   as the unique nontrivial square Fibonacci number.

2. The orbit-a polynomial T^2+T-1 has trace -1 at q=2. The Hashimoto
   discriminant is (-1)^2 - 4*2 = -7. Deligne forces Delta < 0,
   so b = |Delta| = 7.

3. alpha^{-1} = F_12 - b = 144 - 7 = 137.

4. Check: is 137 a Fibonacci prime index? Is F_137 prime?

This route uses Ljunggren-Cohn (published theorem) + Deligne 1974
(published theorem) + subtraction. No B_2(167) walk counts needed
for the backbone integer.
"""

print("=== ROUTE 1: LJUNGGREN-COHN + DELIGNE → 137 ===")
print()

# Step 1: Ljunggren-Cohn
print("STEP 1: Ljunggren-Cohn theorem")
print("  The only Fibonacci numbers that are perfect squares:")
squares = []
for n in range(50):
    fn = fibonacci(n)
    if fn > 0 and is_square(fn):
        squares.append((n, fn, int(sqrt(fn))))
        print(f"    F_{n} = {fn} = {int(sqrt(fn))}^2")
print(f"  Nontrivial: F_12 = 144 = 12^2 ONLY")
print(f"  Forced: NB_6 = Z_A^2 = F_12 = 144")

# Step 2: Hashimoto discriminant
print("\nSTEP 2: Hashimoto discriminant (Deligne 1974)")
print("  Orbit-a polynomial: T^2 + T - 1")
print("  Orbit-a trace: -1")
print("  Isogeny degree: q = 2")
print("  Hashimoto disc: (-1)^2 - 4*2 = 1 - 8 = -7")
print("  Deligne forces |lambda| <= 2*sqrt(q) => Delta < 0")
print("  b = |Delta| = 7")

# Step 3: Subtraction
backbone = 144 - 7
print(f"\nSTEP 3: alpha^(-1) = F_12 - b = 144 - 7 = {backbone}")

# Step 4: Is 137 a Fibonacci prime index?
f137 = fibonacci(137)
is_f137_prime = is_prime(f137)
print(f"\nSTEP 4: F_137 is prime? {is_f137_prime}")
print(f"  F_137 has {len(str(f137))} digits")

# The Carmichael connection
print("\n=== CARMICHAEL'S THEOREM EXCEPTIONS ===")
print("The four Fibonacci numbers where Carmichael's primitive-factor")
print("theorem fails: F_1=1, F_2=1, F_6=8, F_12=144")
print(f"  F_6 = {fibonacci(6)} = rank(E_8)")
print(f"  F_12 = {fibonacci(12)} = NB_6 = Z_A^2")
print("Both Carmichael exceptions above F_2 are framework constants.")

# The FPI structure of the derivation
print("\n=== FIBONACCI PRIME INDEX STRUCTURE ===")
fpi = []
for n in range(2, 200):
    if is_prime(fibonacci(n)):
        fpi.append(n)

print(f"FPIs up to 200: {fpi}")
print(f"\nIn the derivation:")
print(f"  F_12 = 144: index 12 = Z_A (not an FPI, but product of FPIs 4*3)")
print(f"  b = 7: IS an FPI (F_7 = 13 is prime)")
print(f"  137: IS an FPI (F_137 is prime)")
print(f"  alpha^(-1) = (Carmichael exception) - (FPI) = (FPI)")

# Are the non-FPI framework constants all "FPI + 1"?
print("\n=== NON-FPI FRAMEWORK CONSTANTS ===")
non_fpi_fw = {
    'rank_E8': 8, 'Z_A': 12, 'dim_G2': 14, 'n_e': 107,
    'NB6': 144, 'p_alpha': 167
}
for name, val in sorted(non_fpi_fw.items(), key=lambda x: x[1]):
    nearest_below = max(f for f in fpi if f < val)
    nearest_above = min(f for f in fpi if f > val) if any(f > val for f in fpi) else None
    gap_below = val - nearest_below
    print(f"  {name:>10} = {val:>4}: nearest FPI below = {nearest_below} (gap +{gap_below})")

# Check: Carmichael exception - FPI = FPI pattern
print("\n=== CARMICHAEL - FPI = FPI PATTERN ===")
carmichael_exceptions = [8, 144]  # nontrivial ones: F_6=8, F_12=144
for ce in carmichael_exceptions:
    print(f"  Carmichael exception {ce}:")
    for f in fpi:
        if f < ce:
            result = ce - f
            is_result_fpi = result in fpi
            if is_result_fpi:
                print(f"    {ce} - {f} = {result} IS an FPI ***")

# The deeper question: pairwise differences of FPIs
print("\n=== PAIRWISE DIFFERENCES OF CONSECUTIVE FPIs ===")
for i in range(len(fpi)-1):
    diff = fpi[i+1] - fpi[i]
    is_fw = diff in [1,2,3,4,5,6,7,8,11,12,13,14,17,23,29,47]
    print(f"  {fpi[i+1]} - {fpi[i]} = {diff}  framework? {is_fw}")

print("\nDONE")
