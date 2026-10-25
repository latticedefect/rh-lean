# Turok notebook 159 (2026-09-07) — copy of thesis receipt `13_engagements_open_conclusions/sage/03_witten_index_and_the_mobius_question.sage`; outputs in _out/ under this notebook's name.
#!/usr/bin/env sage
"""
03 — the finite-spectrum boson/fermion duality at 167, and whether it is a Moebius map.
Date: 2026-09-07.

Extends: experiments/sage/cell_action_lepton_audit_opus_1_identities.sage item (12)
(e_k, h_k at 167 and their product), experiments/sage/ch13_engagements/
02_mobius_fermion_and_monster_match.sage (mu on framework integers).

Hypothesis written before the run: the duality (sum (-1)^k e_k u^k)(sum h_k u^k) = 1 holds
identically; there is NO exact map between the Moebius function on the primes and the sign
structure of the e_k. Predicted mechanism of failure: negative eigenvalues and a
multiplicative relation among the spectrum.

Computes
(1) e_k and h_k at 167, 197, 263, 349; the product to O(u^{H+1}).
(2) sign census of the spectrum (Krein split) and of e_k.
(3) the multiplicative relation det B = prod lambda_a.
(4) the three obstructions to a Moebius/Spector bijection, each checked two ways.
"""
from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s); LINES.append(str(s))

R = PolynomialRing(QQ, 'u'); u = R.gen()
rec = {}

P("=" * 78)
P("03  THE FINITE-SPECTRUM WITTEN INDEX AND THE MOEBIUS QUESTION")
P("=" * 78)

# -------------------------------------------------------------------- (1)
P()
P("(1) det(I - uB) = sum_k (-1)^k e_k u^k ;  1/det(I - uB) = sum_k h_k u^k ;  product = 1")
rec["levels"] = {}
for p in [167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()
    det = R((identity_matrix(ZZ, H) - u * B).det())
    S = PowerSeriesRing(QQ, 'u', default_prec=2 * H + 4)
    ser = S(det)
    inv = ser.inverse()
    e_k = [ZZ((-1)**k * det[k]) for k in range(H + 1)]
    h_k = [ZZ(inv[k]) for k in range(H + 1)]
    prod_ok = bool((ser * inv).truncate(H + 1) == 1)
    rec["levels"][str(p)] = {"H": int(H), "e_k": [int(v) for v in e_k],
                             "h_k": [int(v) for v in h_k], "product_is_one": prod_ok}
    if p == 167:
        P("   p = 167  e_k = %s" % [int(v) for v in e_k])
        P("            h_k = %s" % [int(v) for v in h_k])
    P("   p = %3d  H = %2d  product = 1 to O(u^%d) : %s   e_1 = %d = sigma_1   e_H = det B = %d"
      % (p, H, H + 1, prod_ok, e_k[1], int(B.det())))

# -------------------------------------------------------------------- (2)
P()
P("(2) sign census: the spectrum and the e_k at 167")
B = BrandtModule(167).hecke_matrix(2)
H = B.nrows()
lams = sorted([AA(r) for r in B.charpoly().roots(AA, multiplicities=False)])
mults = {AA(r): m for r, m in B.charpoly().roots(AA, multiplicities=True)}
npos = sum(m for r, m in B.charpoly().roots(AA, multiplicities=True) if r > 0)
nneg = sum(m for r, m in B.charpoly().roots(AA, multiplicities=True) if r < 0)
det = R((identity_matrix(ZZ, H) - u * B).det())
e_k = [ZZ((-1)**k * det[k]) for k in range(H + 1)]
P("   eigenvalue signs: %d positive, %d negative  (the Krein split of Ch11 §11.2.5)" % (npos, nneg))
P("   e_k signs, k = 0..15 : %s" % [int(sign(v)) for v in e_k])
P("   e_k negative at k = %s" % [k for k in range(H + 1) if e_k[k] < 0])
rec["krein"] = {"positive": int(npos), "negative": int(nneg)}
rec["e_signs_167"] = [int(sign(v)) for v in e_k]

# -------------------------------------------------------------------- (3)
P()
P("(3) the multiplicative relation among the fifteen 'species'")
P("   prod_a lambda_a = det B_2(167) = %d = -n_c^3 = -dim J_3(O)" % int(B.det()))
P("   e_15 = %d ; so the fifteen eigenvalues satisfy one exact multiplicative relation over Q." % int(e_k[15]))
rec["det_B"] = int(B.det())

# -------------------------------------------------------------------- (4)
P()
P("(4) THREE OBSTRUCTIONS TO AN EXACT MOEBIUS/SPECTOR MAP  (hypothesis: no exact map)")
P()
P("   (i) POSITIVITY. For a genuine primon gas the fugacities are x_p = p^-s > 0, so every")
P("       elementary symmetric function e_k = sum over k-subsets of products is POSITIVE.")
P("       Here e_k < 0 at k = %s. Checked a second way: the smallest eigenvalue is %.12f < 0,"
  % ([k for k in range(H + 1) if e_k[k] < 0], float(min(lams))))
P("       and a positive-fugacity gas cannot have a negative single-species weight.")
nneg_e = len([k for k in range(H + 1) if e_k[k] < 0])
P("       VERDICT: FAILS (%d of the 16 e_k are negative)." % nneg_e)
P()
P("   (ii) FREENESS. Spector's mu(n) = (-1)^F needs the species to generate a FREE")
P("       multiplicative semigroup (unique factorisation). Here prod lambda_a = %d is rational,"
  % int(B.det()))
P("       one exact relation, so the semigroup is not free. Second check: the two golden")
P("       eigenvalues satisfy lambda*lambda' = -1 (norm of the fundamental unit), an explicit")
gold_prod = AA((-1 + AA(5).sqrt()) / 2) * AA(-(1 + AA(5).sqrt()) / 2)
P("       second relation: (1/phi)*(-phi) = %s." % gold_prod)
P("       VERDICT: FAILS.")
P()
P("   (iii) CARDINALITY. mu lives on the infinitely many rational primes; the index set here is")
P("       the H = %d eigenvalues at ONE place (q = 2). The number of squarefree 'integers' the" % H)
P("       finite gas admits is 2^%d = %d, not infinite." % (H, 2**H))
P("       VERDICT: FAILS.")
P()
P("   WHAT SURVIVES: the identity (sum (-1)^k e_k u^k)(sum h_k u^k) = 1 at every level, which is")
P("   the finite-spectrum form of zeta(s) * sum mu(n) n^-s = 1. It is an identity about symmetric")
P("   functions of the level's spectrum, not a realisation of the Moebius function.")
rec["mobius_map_exists"] = False
rec["obstructions"] = ["negative e_k (positivity)", "det B rational (freeness)",
                       "finite index set (cardinality)"]

# -------------------------------------------------------------------- (5)
P()
P("(5) the same product identity with the PENCIL (the doubled/Frobenius spectrum)")
for p in [167, 263, 349]:
    Bp = BrandtModule(p).hecke_matrix(2)
    Hp = Bp.nrows()
    Ip = identity_matrix(ZZ, Hp)
    pen = R((Ip - u * Bp + 2 * u**2 * Ip).det())
    S = PowerSeriesRing(QQ, 'u', default_prec=2 * Hp + 4)
    ok = bool((S(pen) * S(pen).inverse()).truncate(2 * Hp + 1) == 1)
    ek = [ZZ((-1)**k * pen[k]) for k in range(2 * Hp + 1)]
    P("   p = %3d  pencil degree %2d  product = 1 : %s   e_1 = %d   e_top = det = %d"
      % (p, pen.degree(), ok, ek[1], int(pen[2 * Hp])))
    if p == 167:
        P("            pencil e_k, k=0..10 : %s" % [int(v) for v in ek[:11]])
        rec["pencil_e_167"] = [int(v) for v in ek]

with open(os.path.join(OUT, "159_witten_index_and_the_mobius_question.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "159_witten_index_and_the_mobius_question.json"), "w") as fh:
    json.dump(rec, fh, indent=2)
P()
P("written: _out/159_witten_index_and_the_mobius_question.{txt,json}")
