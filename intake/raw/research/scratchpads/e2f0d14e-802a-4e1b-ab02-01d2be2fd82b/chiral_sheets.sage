# Chirality test: (1) mirror rule k(conj pi) = -k(pi) mod 3; (2) with the right-handed choice
# (Im pi > 0) at every p, are the sheets uniform or does handedness select one?
import cmath, math
from collections import Counter
K.<w> = NumberField(x^2 + x + 1); sqrtm3 = 1 + 2*w
emb = [e for e in K.embeddings(CC) if e(w).imag() > 0][0]
def primary(pi):
    for u in [1, -1, w, -w, w^2, -w^2]:
        q = u * pi
        if q[0] % 3 == 2 and q[1] % 3 == 0: return q
def sheet(pi, p):
    F = K.residue_field(K.ideal(pi)); wF = F(w)
    tr = float((1 / (pi * sqrtm3)).trace()); z = [1, complex(emb(w)), complex(emb(w))**2]
    g = 0j
    for xi in range(1, p):
        r = F(xi) ** ((p - 1) // 3)
        g += z[0 if r == 1 else (1 if r == wF else 2)] * cmath.exp(2j * math.pi * tr * xi)
    gam = g / math.sqrt(p); a = complex(emb(pi)); a /= abs(a)
    return int(round(float((cmath.phase(gam) - cmath.phase(a) / 3) / (2 * math.pi / 3)))) % 3
mirror_ok, right = 0, []
ps = [p for p in prime_range(7, 1500) if p % 3 == 1]
for p in ps:
    pi = primary(K.ideal(p).factor()[0][0].gens_reduced()[0]); pib = pi.conjugate()
    k1, k2 = sheet(pi, p), sheet(pib, p)
    mirror_ok += int((k1 + k2) % 3 == 0)
    right.append(k1 if complex(emb(pi)).imag > 0 else k2)
c = Counter(right); n = len(right); e = n / 3
chi2 = sum((c[k] - e) ** 2 / e for k in range(3))
print(f"mirror rule k(conj pi) = -k(pi): holds at {mirror_ok}/{n} primes")
print(f"right-handed pi (Im > 0): sheet counts {dict(sorted(c.items()))}, chi2 = {float(chi2):.2f} on 2 df (5% cut 5.99)")
