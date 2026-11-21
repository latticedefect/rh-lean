# Quick test (Tom 2026-11-21, "we should have the same theta lifts on the modular forms"): TLiftK takes a definite
# Hermitian space with Gram matrix 1 (X.J = 1). A definite quaternion algebra B = E + E j (E = Q(sqrt -d), j^2 = -c) has
# reduced norm N(a) + c N(b), Gram matrix diag(1, c) over E. Which presentation of B_{p,inf} has c = 1?
# Column 4: (-3, -p), the record's CM field Q(sqrt -3) at p = 2 mod 3 (Gram diag(1, p)); column 5: (-p, -1) (Gram 1 over Q(sqrt -p)).
for p in [7,11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,139,151,163,167, 5, 13, 17, 29, 37, 41]:
    print(p, p % 3, p % 4, QuaternionAlgebra(QQ,-3,-p).ramified_primes(), QuaternionAlgebra(QQ,-p,-1).ramified_primes())
