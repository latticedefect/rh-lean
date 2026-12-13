# Quick test (2026-12-13), not a receipt: Ramanujan's Delta at primes p < 100. alpha_p = tau(p)/2 + sqrt(tau(p)^2/4 - p^11)
# (tau even), alpha conj(alpha) = p^11, e^{2 i theta_p} = alpha/conj(alpha). Is it a root of unity, and is its valuation at
# the primes above p nonzero? If every p passes, the angles theta_p (p < 100) with pi are Q-linearly independent (the
# valuation argument of compute/receipts/2026-12-13_phase_independence_lindep), the input of the holonomy door.
from sage.all import delta_qexp, QuadraticField, prime_range
N = 100
q = delta_qexp(N + 1)
bad = []
for p in prime_range(2, N):
    t = int(q[p]); assert t % 2 == 0
    b = t // 2; D = p ** 11 - b * b; assert D > 0
    K = QuadraticField(-D, 'w'); w = K.gen(); al = b + w
    assert al.norm() == p ** 11
    r = al / al.conjugate()
    vals = [int(r.valuation(P)) for P, e in K.ideal(p).factor()]
    split = len(vals) == 2
    tors = str(r.multiplicative_order()) != '+Infinity'
    ordinary = t % p != 0
    print(f"p={p:3d} tau={t:>22d} disc={K.discriminant():>26d} split={split} ordinary={ordinary} vals={vals} torsion={tors}")
    if tors or all(v == 0 for v in vals): bad.append(p)
print("primes failing:", bad)
