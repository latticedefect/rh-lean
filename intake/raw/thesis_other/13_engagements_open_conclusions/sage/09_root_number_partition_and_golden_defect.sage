#!/usr/bin/env sage
"""
09 — §13.1.7c's root-number partition and §13.1.30's golden sector, re-derived independently.
Date: 2026-09-07.

Extends: receipts 159, 121 (the three original verifications of the Fricke partition),
11_qm_brandt_arithmetic/sage/97 (L'(f_6^sigma,1) at both places),
07_mass_spectrum/sage/86 (det(I - B - B^2) and the golden defect 11 at 74 primes),
11_qm_brandt_arithmetic/sage/140 (the same L-values from the completed-L expansion).

No PARI L-function machinery is used: every L-value below is the exponential / E_1 sum of the
completed functional equation, fed by Sage's q-expansions.

Hypothesis written before the run: the golden orbit has a_167 = -1 (Fricke w = +1, root number
-1, L(1) = 0 at both places) and the wild orbit a_167 = +1 (root number +1, L(1) != 0); the
golden derivatives are 0.81964228357730 and 1.11670077306332.

Computes
(1) a_167 per Galois orbit, hence w_167 and the root number.
(2) L(f^sigma, 1) for the twelve wild embeddings; L(f^sigma, 1) = 0 for the golden pair.
(3) L'(f_6^sigma, 1) at both golden places.
(4) the golden-closure defect lambda^2 + lambda - 1 per sector, and det(I - B - B^2) at four levels.
"""
from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s); LINES.append(str(s))

RF = RealField(160)
rec = {}
N = 167
PREC = 400

P("=" * 78)
P("09  THE ROOT-NUMBER PARTITION AT 167 AND THE GOLDEN DEFECT, RE-DERIVED")
P("=" * 78)

forms = Newforms(N, 2, names='a')
sqN = RF(N).sqrt()
twopi = 2 * RF.pi()

P()
P("(1) the Fricke partition from the q-expansion")
P("     orbit  degree   a_2 (min poly)                       a_167   w_167 = -a_167   root number eps = a_167")
P("     " + "-" * 104)
orows = []
for i, f in enumerate(forms):
    K = f.hecke_eigenvalue_field()
    a167 = f[N]
    mp = K.defining_polynomial() if K.degree() > 1 else None
    P("     %3d    %5d   %-34s  %5s      %5s            %5s"
      % (i, K.degree(), str(f[2].minpoly()) if K.degree() > 1 else str(f[2]),
         a167, -a167, a167))
    orows.append({"orbit": int(i), "degree": int(K.degree()), "a_167": str(a167),
                  "w_167": str(-a167), "eps": str(a167)})
rec["orbits"] = orows

P()
P("(2)(3) the L-values, from the completed functional equation (no PARI)")
qexp_prec = 260
lrows = []
for i, f in enumerate(forms):
    K = f.hecke_eigenvalue_field()
    eps = ZZ(f[N])
    qe = f.q_expansion(qexp_prec)
    embs = K.real_embeddings(200) if K.degree() > 1 else [lambda x: x]
    for j, emb in enumerate(embs):
        an = [RF(0)] + [RF(emb(qe[n])) for n in range(1, qexp_prec)]
        if eps == 1:
            Lval = 2 * sum(an[n] / n * (-twopi * n / sqN).exp() for n in range(1, qexp_prec))
            Lder = None
        else:
            Lval = RF(0)
            Lder = 2 * sum(an[n] / n * RF(exponential_integral_1(RealField(200)(twopi * n / sqN)))
                           for n in range(1, qexp_prec))
        lrows.append({"orbit": int(i), "embedding": int(j), "eps": int(eps),
                      "a_2": str(RF(emb(qe[2])) if K.degree() > 1 else qe[2]),
                      "L_1": str(Lval), "Lprime_1": (str(Lder) if Lder is not None else None)})
        if eps == -1:
            P("     orbit %d emb %2d  eps = -1  a_2 = %+.15f   L(1) = 0 (forced)   L'(1) = %.20f"
              % (i, j, float(RF(emb(qe[2]))), float(Lder)))
        else:
            P("     orbit %d emb %2d  eps = +1  a_2 = %+.15f   L(1) = %.20f"
              % (i, j, float(RF(emb(qe[2]))), float(Lval)))
rec["L_values"] = lrows
wild = [r for r in lrows if r["eps"] == 1]
P()
P("     wild sector: %d embeddings, L(1) range [%.12f, %.12f], mean %.12f"
  % (len(wild), min(float(r["L_1"]) for r in wild), max(float(r["L_1"]) for r in wild),
     sum(float(r["L_1"]) for r in wild) / len(wild)))
P("     §13.1.7c quotes L(f,1) = 0.8826 for the wild sector; the closest embedding is %.12f"
  % min((abs(float(r["L_1"]) - 0.8826), float(r["L_1"])) for r in wild)[1])

# -------------------------------------------------------------------- (4)
P()
P("(4) the golden-closure defect lambda^2 + lambda - 1, by sector, and det(I - B - B^2)")
T = PolynomialRing(QQ, 'T').gen()
rec["golden_defect"] = {}
for p in [167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()
    d = (identity_matrix(ZZ, H) - B - B * B).det()
    cp = B.charpoly('T')
    quo = cp.quo_rem(T - 3)[0]
    P("    p = %3d  det(I - B - B^2) = %s   = (-1)^H prod (l^2+l-1) ; factor %s"
      % (p, d, factor(d) if d != 0 else "0"))
    rec["golden_defect"][str(p)] = {"det": int(d)}
P()
P("    the Eisenstein defect 3^2 + 3 - 1 = %d = beta_0 at every level." % (9 + 3 - 1))
B = BrandtModule(167).hecke_matrix(2)
cp = B.charpoly('T')
Qa = T**2 + T - 1
Qb = cp.quo_rem((T - 3) * Qa)[0]
lb = []
for r, m in Qb.roots(AA, multiplicities=True):
    lb += [AA(r)] * m
p3 = sum(l**3 for l in lb)
P("    §13.1.30's orbit-b 3-step return: sum over the 12 wild eigenvalues of lambda^3 = %s"
  % (QQ(p3) if p3 in QQ else p3))
P("    the two 11's are different constructions: 3^2 + 3 - 1 = 11 (the Eisenstein golden defect,")
P("    receipt 07/86) and sum_b lambda^3 = 11 (the orbit-b third power sum, §13.1.30). Recorded")
P("    as an observation, no identification attached.")
rec["orbit_b_p3"] = int(QQ(p3)) if p3 in QQ else str(p3)

with open(os.path.join(OUT, "09_root_number_partition_and_golden_defect.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "09_root_number_partition_and_golden_defect.json"), "w") as fh:
    json.dump(rec, fh, indent=2)
P()
P("written: _out/09_root_number_partition_and_golden_defect.{txt,json}")
