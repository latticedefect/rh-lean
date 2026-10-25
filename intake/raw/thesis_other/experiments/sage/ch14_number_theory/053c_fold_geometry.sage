#!/usr/bin/env sage
# 053c: the fold geometry of the core triangle (Tom's folding axiom at the
# Pythagorean core). Exact identities, each asserted:
# (1) consecutive-integer Pythagorean closure is UNIQUE at n = 4 = q^2;
# (2) (3,4,5) = the ledger triple (n-1, n, n+1) of the first fold;
# (3) the scaffold = polynomials in the flip q = 2, alpha^-1 = 9q^4-2q^2+1.
q = 2
a, b_, c = q^2 - 1, q^2, q^2 + 1
assert (a, b_, c) == (3, 4, 5) and a^2 + b_^2 == c^2
R.<n> = ZZ[]
roots = ((n-1)^2 + n^2 - (n+1)^2).roots(multiplicities=False)
assert set(roots) == {0, 4}              # unique nontrivial closure at n = 4
assert is_prime(a) and is_prime(c) and not is_prime(b_)   # fold flanked by primes
ZA, L8s, S2, NB6 = a+b_+c, a*b_+b_*c+a*c, a^2+b_^2+c^2, (a+b_+c)^2
assert (ZA, L8s, S2, NB6) == (12, 47, 50, 144)
assert L8s == lucas_number2(8, 1, -1)                     # Sum ab IS "L_8"
assert (3*q^2, 3*q^4-1, 3*q^4+2, 9*q^4) == (ZA, L8s, S2, NB6)
alpha_inv = 9*q^4 - 2*q^2 + 1
assert alpha_inv == NB6 - (ZA - c) == 137                 # 144 - 7, b = 2q^2-1
print("053c: ALL EXACT —")
print("  (3,4,5) = (q^2-1, q^2, q^2+1) at q=2; closure unique at n=4")
print("  ledger triple of the first fold; flanks prime, middle folded")
print("  Z_A=3q^2  Sum_ab=3q^4-1=L_8  Sum_a2=3q^4+2  NB6=9q^4")
print("  alpha^-1 = 9q^4 - 2q^2 + 1 = %d" % alpha_inv)
