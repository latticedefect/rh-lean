from sage.all import *
for k in [12,16,18,20,22,24,30]:
    b = bernoulli(k); print(k, b, factor(b.numerator()))
M = abs(bernoulli(12))/24 * prod(abs(bernoulli(2*j))/(4*j) for j in range(1,12))
print("rank-24 mass =", M, " numerator primes:", [p for p,e in factor(M.numerator())])
print("43867 irregular? (divides num B_18, 18 <= 43867-3):", is_prime(43867))
