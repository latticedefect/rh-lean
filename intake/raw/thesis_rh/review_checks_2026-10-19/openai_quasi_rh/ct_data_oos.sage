# Does Tom's complex-time / 6pi construction predict the cubic Gauss sum sheets?
# Target (115 split primes p = 1 mod 3 below 1500): Gauss phase phi_p = arg gamma(pi), sheet k_p in {0,1,2}
#   with gamma^3 = angle(pi), phi_p = arg(angle)/3 + 2 pi k_p / 3.
# Model 1 (time phases, KISSING/SIGNED-COMPLEX-WAVE): theta_p(t) = t log p wound on 6pi:
#   sheet_hat = floor(theta / 2pi) mod 3 ; phase_hat = (theta mod 6pi) / 3.   Scan t in (0, 300].
# Model 2 (FrobeniusTrace e^{-iBt}): Sato-Tate angle of each level-167 eigenform (14 embeddings,
#   incl. the golden Q(sqrt5) doublet) at p; sheet_hat = floor(3 theta/pi) mod 3 (theta tripled on 6pi).
# Scores: sheet matches (best of 6 relabelings: k -> +-k + c) and circular correlation mean cos(phi - phi_hat).
# Null: identical search on shuffled targets (200 shuffles); report the fraction of shuffles >= observed.
import numpy as np, cmath, math
K.<w> = NumberField(x^2 + x + 1)
sqrtm3 = 1 + 2*w
emb = [e for e in K.embeddings(CC) if e(w).imag() > 0][0]
def primary(pi):
    for u in [1, -1, w, -w, w^2, -w^2]:
        q = u * pi
        if q[0] % 3 == 2 and q[1] % 3 == 0: return q
P, PHI, KS = [], [], []
for p in prime_range(1500, 4000):
    if p % 3 != 1: continue
    pi = primary(K.ideal(p).factor()[0][0].gens_reduced()[0])
    F = K.residue_field(K.ideal(pi)); wF = F(w)
    tr = float((1 / (pi * sqrtm3)).trace()); z = [1, complex(emb(w)), complex(emb(w))**2]
    g = 0j
    for xi in range(1, p):
        r = F(xi) ** ((p - 1) // 3)
        g += z[0 if r == 1 else (1 if r == wF else 2)] * cmath.exp(2j * math.pi * tr * xi)
    gam = g / math.sqrt(p); a = complex(emb(pi)); a /= abs(a)
    k = int(round(float((cmath.phase(gam) - cmath.phase(a) / 3) / (2 * math.pi / 3)))) % 3
    P.append(int(p)); PHI.append(cmath.phase(gam) % (2 * math.pi)); KS.append(k)

fams = []
for f in Newforms(167, names='c'):
    Kf = f.base_ring(); qe = f.q_expansion(max(P) + 2)
    embs = Kf.embeddings(RR) if Kf != QQ else [lambda v: RR(v)]
    for e in embs:
        fams.append([str(Kf.degree() if Kf != QQ else 1), [float(e(qe[p])) for p in P]])
import json
json.dump({"P": [int(v) for v in P], "PHI": [float(v) for v in PHI], "KS": [int(v) for v in KS], "fams": fams}, open("ct_data_oos.json", "w"))
print("wrote", len(P), "primes,", len(fams), "eigenform embeddings")
