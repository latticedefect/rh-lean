# Sheet index of the normalized cubic Gauss sum on the 6pi (three-sheeted) cover:
#   gamma(pi)^3 = angle(pi)  =>  arg gamma = arg(angle)/3 + 2 pi k/3,  k = sheet in {0,1,2}
# (primary pi = 2 mod 3, psi(x) = e(Tr(x/(pi sqrt(-3))))).  Heath-Brown--Patterson: k equidistributed.
load('zomega_families.sage') if False else None
import cmath, math
K.<w> = NumberField(x^2 + x + 1)
O = K.ring_of_integers(); sqrtm3 = 1 + 2*w
emb = [e for e in K.embeddings(CC) if e(w).imag() > 0][0]
def primary(pi):
    for u in [1, -1, w, -w, w^2, -w^2]:
        q = u * pi
        if q[0] % 3 == 2 and q[1] % 3 == 0: return q
out = []
for p in prime_range(7, 1500):
    if p % 3 != 1: continue
    pi = primary(K.ideal(p).factor()[0][0].gens_reduced()[0])
    F = K.residue_field(K.ideal(pi)); wF = F(w)
    tr = float((1 / (pi * sqrtm3)).trace())
    z = [1, complex(emb(w)), complex(emb(w))**2]
    g = 0j
    for xi in range(1, p):
        r = F(xi) ** ((p - 1) // 3)
        k = 0 if r == 1 else (1 if r == wF else 2)
        g += z[k] * cmath.exp(2j * math.pi * tr * xi)
    gam = g / math.sqrt(p)
    a = complex(emb(pi)); a /= abs(a)
    base = cmath.phase(a) / 3
    k = int(round(float((cmath.phase(gam) - base) / (2 * math.pi / 3)))) % 3
    out.append((p, k, abs(gam**3 - a)))
from collections import Counter
print("primes:", len(out), " max |gamma^3 - angle| =", max(e for _,_,e in out))
print("sheet counts:", dict(Counter(k for _,k,_ in out)))
open("cubic_gauss_sheets.csv","w").write("p,sheet\n" + "".join(f"{p},{k}\n" for p,k,_ in out))
print("first 40 (p:k):", " ".join(f"{p}:{k}" for p,k,_ in out[:40]))
