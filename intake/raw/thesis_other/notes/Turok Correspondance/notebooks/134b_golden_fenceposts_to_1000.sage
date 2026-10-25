# 134b_golden_fenceposts_to_1000.sage  (2026-09-05)
# Golden closure x^2+x-1 | charpoly(B_2(p)) for every prime 5 <= p < 1000, with the corner class (p mod 12, (p/7)) and p mod 4.
# Tests the observation from receipt 134: every golden prime below 400 has p ≡ 3 (mod 4) (the time corner j=1728 supersingular).
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
x = polygen(QQ, 'x'); golden = x^2 + x - 1
def ctype(p):
    return ("both" if (p % 3 == 2 and p % 4 == 3) else "ω only" if p % 3 == 2 else "i only" if p % 4 == 3 else "neither", "inert" if kronecker(p, 7) == -1 else "split")
gold = []; n = 0
for p in prime_range(5, 1000):
    B = BrandtModule(p).hecke_matrix(2)
    if B.nrows() < 2: continue
    n += 1
    if golden.divides(B.charpoly()): gold.append(int(p))
print("primes tested: %d ; golden primes < 1000 (%d): %s" % (n, len(gold), gold))
print("p mod 4 of golden primes:", [p % 4 for p in gold], "; all ≡ 3 (mod 4):", all(p % 4 == 3 for p in gold))
print("p mod 12 of golden primes:", [p % 12 for p in gold])
from collections import Counter
print("corner types of golden primes:", sorted(Counter(ctype(p) for p in gold).items()))
print("H(p) at golden primes:", [(p, BrandtModule(p).dimension()) for p in gold])
print("fraction of primes ≡ 3 (mod 4) among all tested: %.3f ; among golden: %.3f" % (sum(1 for p in prime_range(5, 1000) if p % 4 == 3)/n, sum(1 for p in gold if p % 4 == 3)/len(gold)))
json.dump(dict(golden=gold, mod4=[p % 4 for p in gold], types=[ctype(p) for p in gold], H=[(p, int(BrandtModule(p).dimension())) for p in gold]), open(os.path.join(OUT, "134b_golden_fenceposts_to_1000.json"), "w"), indent=1, default=str)
