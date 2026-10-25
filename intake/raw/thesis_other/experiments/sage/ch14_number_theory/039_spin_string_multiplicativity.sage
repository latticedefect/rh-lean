#!/usr/bin/env sage
# 039: Tom's axiom test — prime = irreducible spin-string count.
# Composite spin counts must FACTOR into commuting sub-rotations
# (U(mn) > U(m)xU(n)); overtones obey the p^m recursion. On the operator
# this IS Hecke multiplicativity — tested on the actual B(167), plus the
# frequency-mode reading: primon-gas energies ln p, Z = zeta (Julia).
B = BrandtModule(167)
T = {n: B.hecke_matrix(n) for n in [2,3,5,7,11,13,14,15,21,35,4,8,9,25,49]}
# composite = product of commuting irreducibles (coprime factorization)
assert T[15] == T[3]*T[5] == T[5]*T[3]
assert T[14] == T[2]*T[7] == T[7]*T[2]
assert T[21] == T[3]*T[7]
assert T[35] == T[5]*T[7]
print("composite spin counts FACTOR: T15=T3*T5, T14=T2*T7, T21=T3*T7, T35=T5*T7  [exact]")
# overtones = the p^m recursion (new content only at prime powers)
for p in [2,3,5,7]:
    assert T[p^2] == T[p]^2 - p*identity_matrix(B.dimension())
print("overtones: T_{p^2} = T_p^2 - p  at p=2,3,5,7  [exact]")
# frequency modes: ledger lag of channel p is log p (the primon-gas energy);
# the mass/Perron mode at channel p is p+1, gap (sqrt p - 1)^2 (031/ch9):
for p in [2,3,5,7,11,13]:
    ev = sorted(T[p].change_ring(QQ).eigenvalues(), key=lambda x: -abs(x))
    assert ev[0] == p+1
print("Perron mode = p+1 at every prime channel (the spin-string vacuum mode) [exact]")
print("=> the von Mangoldt support (only p^m lags) IS Hecke multiplicativity:")
print("   composite channels are products, never new — Tom's axiom, operator form.")
