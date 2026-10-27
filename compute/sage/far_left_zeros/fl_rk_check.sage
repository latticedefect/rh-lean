# exactness of the numpy r_K sieve against Sage: ideals of Q(sqrt -3) by norm (m <= 3000) and divisor sums (2000 random m <= 4.5e6)
import sys; sys.path.insert(0, '.')
from fl_rows import rK_table
K.<a> = QuadraticField(-3)
M = 3000
r = rK_table(4500000)
I = K.ideals_of_bdd_norm(M)
bad = [m for m in range(1, M + 1) if len(I[m]) != r[m]]
print("ideals_of_bdd_norm vs sieve, m <= %d: mismatches %d" % (M, len(bad)))
set_random_seed(20261026)
ms = [ZZ.random_element(1, 4500001) for _ in range(2000)]
bad2 = [m for m in ms if sum(kronecker_symbol(-3, d) for d in divisors(m)) != r[m]]
print("sum_{d|m} kronecker(-3,d) vs sieve, 2000 random m <= 4.5e6: mismatches %d" % len(bad2))
print("r_K(73), r_K(67), r_K(91) =", r[73], r[67], r[91])
