# 19_ogg_primes_and_quotient_genera.sage  (2026-09-03)
# Re-verifies write-up §5 (Ogg paragraph; thesis receipts experiments/sage/ch13_engagements/09, 46_T2_seventyone_knee):
# g(X_0^+(p)) = dim of the w_p = +1 eigenspace of S_2(Gamma_0(p)) under the Atkin-Lehner involution, computed by
# modular symbols, for the four levels (expected 2, 6, 5, 11 = N_- of notebook 05) and for all primes p < 200;
# the primes with g(X_0^+(p)) = 0 (Ogg: exactly the 15 prime divisors of |M|); the genus g(X_0(p)) alongside.
# Numbers only.
from sage.all import *

def gplus(p):
    S = ModularSymbols(Gamma0(p), 2, sign=1).cuspidal_subspace()
    W = S.atkin_lehner_operator(p)
    return (W - 1).kernel().dimension(), S.dimension()

print("p | g(X_0(p)) | g(X_0^+(p)) = dim(w_p = +1) | dim(w_p = -1)")
for p in [167, 197, 263, 349]:
    gp, g = gplus(p)
    print("%4d | %2d | %2d | %2d" % (p, g, gp, g - gp))
print("expected g^+ = 2, 6, 5, 11 (= N_- of U_p from notebook 05); sum =", sum(gplus(p)[0] for p in [167,197,263,349]))
print()
zero = [p for p in prime_range(2, 200) if gplus(p)[0] == 0]
monster = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]
print("primes p < 200 with g(X_0^+(p)) = 0:", zero)
print("Monster primes:", monster, " equal:", zero == monster)
print("g^+ for the first primes above 71:", [(p, gplus(p)[0]) for p in prime_range(72, 120)])

# ---- the golden-even-sector scan (Ch13 §13.1.4; receipt experiments/sage/ch13_engagements/11_vacuum_golden_resonance.sage) ----
# condition: x^2 + x - 1 divides the charpoly of T_2 restricted to the w_p = +1 cuspidal sector, for primes p < 280
x = polygen(QQ, 'x'); hits = []
for p in prime_range(5, 280):
    S = ModularSymbols(Gamma0(p), 2, sign=1).cuspidal_subspace()
    W = S.atkin_lehner_operator(p).matrix(); V = (W - 1).left_kernel()
    if V.dimension() == 0: continue
    T2 = S.hecke_matrix(2).restrict(V)
    if (T2.charpoly(x) % (x**2 + x - 1)) == 0: hits.append(p)
print()
print("primes p < 280 with x^2 + x - 1 | charpoly(T_2 on the w_p = +1 cuspidal sector):", hits, " ; all = 11 mod 12:", all(p % 12 == 11 for p in hits))
print("expected (chapter): [107, 167, 191, 251]")
