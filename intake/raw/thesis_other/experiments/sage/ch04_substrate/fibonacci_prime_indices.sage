#!/usr/bin/env sage
"""
Test: which framework constants are Fibonacci prime indices?
A Fibonacci prime index n is an n such that F_n is prime.
Known: {3,4,5,7,11,13,17,23,29,43,47,83,131,137,359,431,433,449,509,569,571,...}

Check: 137, 167, and all framework constants.
"""

# Known Fibonacci prime indices (from OEIS A001605, verified to large n)
# For small n we can check directly
fib_prime_indices = []
for n in range(2, 200):
    fn = fibonacci(n)
    if is_prime(fn):
        fib_prime_indices.append(n)

print("Fibonacci prime indices up to n=200:")
print(fib_prime_indices)
print(f"Count: {len(fib_prime_indices)}")

# Framework constants to test
fw = {
    'n_c': 3, 'sigma_1': 4, 'S': 5, 'b': 7, 'beta_0': 11, 'N_+': 13,
    'H(197)': 17, 'H(263)': 23, 'H(349)': 29, '43_heegner': 43, 'L_8': 47,
    'sigma_2': 50, '83_bridge': 83, 'n_e': 107, 'Z_A': 12,
    'NB6(23)': 131, 'alpha_inv': 137, 'NB6': 144, 'p_alpha': 167,
    'rank_E8': 8, '120_2I': 120, 'dim_G2': 14, 'dim_F4': 52,
    'dim_E7': 133, 'dim_E8': 248,
    'p_e': 197, 'p_mu': 263, 'p_tau': 349, '431_twin': 431
}

print("\n=== FRAMEWORK CONSTANTS AS FIBONACCI PRIME INDICES ===")
hits = []
misses = []
for name, val in sorted(fw.items(), key=lambda x: x[1]):
    is_fpi = val in fib_prime_indices
    marker = "*** HIT" if is_fpi else ""
    if is_fpi:
        hits.append((name, val))
    else:
        misses.append((name, val))
    print(f"  {name:>15} = {val:>4}  F-prime-index? {str(is_fpi):>5}  {marker}")

print(f"\nHITS: {len(hits)} / {len(fw)}")
for name, val in hits:
    fn = fibonacci(val)
    # F_val is huge, just confirm prime
    print(f"  {name} = {val}: F_{val} is prime (verified)")

print(f"\n167 - 137 = {167 - 137} = h(E_8)")
print(f"Is 167 a Fibonacci prime index? {167 in fib_prime_indices}")

# Check the cascade primes specifically
print("\n=== CASCADE PRIMES as Fibonacci prime indices ===")
for p in [23, 67, 107, 167]:
    print(f"  p={p}: F-prime-index? {p in fib_prime_indices}")

# The near-misses
print("\n=== NEAR-MISSES ===")
for name, val in misses:
    nearest = min(fib_prime_indices, key=lambda x: abs(x - val))
    print(f"  {name} = {val}: nearest FPI = {nearest}, gap = {val - nearest}")

print("\nDONE")
