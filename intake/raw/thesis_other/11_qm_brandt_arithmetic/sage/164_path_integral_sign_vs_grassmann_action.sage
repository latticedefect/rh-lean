# 164_path_integral_sign_vs_grassmann_action.sage  (2026-09-06)
# Test C(d).  Chapter 11 section 11.5.1 / 11.6.8e writes the path integral as the Ihara zeta,
# Gamma_eff = log zeta = -log det(I - uB + 2u^2 I) (receipt 41, Ch10 10.1.4).  The cell-action audit
# (cell_action_lepton_audit.md, 2026-09-06) writes the lepton effective action as
# A_eff = (log phi / 2c)(n - b - delta)^2 - log det(I - uB), one complex Grassmann multiplet.
# Compared here at the same u:
#   (1) the three candidate one-loop terms at u = phi^{-n}: bosonic +1/2 Tr log K, fermionic -Tr log K,
#       and the Ihara/path-integral -log det(I - uB + 2u^2 I), at 167 and at the particle levels;
#   (2) the factorisation det(I - uB + 2u^2 I) = det(I - alpha u B_alpha) style: prod_a (1 - alpha_a u)(1 - beta_a u)
#       with alpha_a beta_a = 2, alpha_a + beta_a = lambda_a -- the Ihara determinant as a product of two
#       linear (Grassmann) determinants over the Satake parameters;
#   (3) the Ward/Eisenstein factor 1 - 3u in both objects;
#   (4) numbers at n = 11.0795 (the muon root) on B_2(167) and on B_2(263).
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s); lines.append(str(s))
R = RealField(220); C = ComplexField(220)
phi = (1 + R(5).sqrt())/2
rec = {"date": "2026-09-06", "rows": []}

NS = {"muon": (263, R("11.079525650466535666371049665251208843166737521840241308524599727")),
      "tau": (349, R("16.944701601623344511232818051510142509144270060853658600838028616"))}

# ---------- (2) the Ihara determinant as two Grassmann determinants
P("(2) THE IHARA DETERMINANT AS A PRODUCT OF TWO LINEAR DETERMINANTS OVER THE SATAKE PARAMETERS")
u = polygen(QQ, 'u')
Fu = u.parent().fraction_field(); uf = Fu(u)
for p in (167, 263, 349):
    B = BrandtModule(p).hecke_matrix(2); H = B.nrows()
    ih = (identity_matrix(u.parent(), H) - u*B + 2*u^2*identity_matrix(u.parent(), H)).det()
    cp = B.charpoly()
    # prod_a (1 - lambda_a u + 2u^2) = u^H * charpoly((1 + 2u^2)/u), exactly in QQ(u)
    exact = Fu(uf^H*cp(( 1 + 2*uf^2)/uf))
    idA = bool(Fu(ih) == exact)
    # the Satake pair at each a: roots of z^2 - lambda_a z + 2 = 0, product 2, sum lambda_a
    prods, sums, absok = [], [], []
    evsA = sorted([R(e) for e in matrix(RDF, B).eigenvalues()], reverse=True)
    for lam in evsA:
        disc = C(lam^2 - 8).sqrt()
        al = (C(lam) + disc)/2; be = (C(lam) - disc)/2
        prods.append(abs(al*be - 2)); sums.append(abs(al + be - lam))
        if abs(lam) <= 2*R(2).sqrt(): absok.append(bool(abs(abs(al) - R(2).sqrt()) < R(10)^(-40)))
    P("  p = %3d  H = %2d  det(I - uB + 2u^2 I) == u^H charpoly((1+2u^2)/u) in QQ(u) : %s" % (p, H, idA))
    P("           Satake pairs: max |alpha beta - 2| = %.2e ; max |alpha + beta - lambda| = %.2e ; |alpha| = sqrt2 for all cuspidal: %s"
      % (max(prods), max(sums), all(absok)))
P("  so the Ihara determinant is the Grassmann determinant of the doubled (Frobenius) spectrum;")
P("  det(I - uB) drops the Verschiebung term 2u^2 and keeps only the Frobenius trace")

# ---------- (1), (3), (4)
P("")
P("(1),(3),(4) THE ONE-LOOP TERMS AT THE LEPTON ROOTS")
for nm, (p_own, n_star) in NS.items():
    x = phi^n_star; uu = 1/x
    for p in (167, p_own):
        B = BrandtModule(p).hecke_matrix(2); H = B.nrows()
        evs = [R(e) for e in matrix(RDF, B).eigenvalues()]
        detK = prod(1 - uu*l for l in evs)
        det_ih = prod(1 - l*uu + 2*uu^2 for l in evs)
        boson = R(1)/2*detK.log()
        fermion = -detK.log()
        ihara = -det_ih.log()
        ward = 1 - 3*uu
        row = {"particle": nm, "n_star": str(n_star), "u": str(uu.n(digits=18)), "level": int(p), "H": int(H),
               "det_I_minus_uB": str(detK.n(digits=18)), "det_ihara": str(det_ih.n(digits=18)),
               "boson_half_Trlog": str(boson.n(digits=18)), "fermion_minus_Trlog": str(fermion.n(digits=18)),
               "ihara_minus_logdet": str(ihara.n(digits=18)), "ward_factor": str(ward.n(digits=18))}
        rec["rows"].append(row)
        P("  %-5s at level %3d : u = %.15e" % (nm, p, uu))
        P("        det(I - uB)           = %.18f    -Tr log K (fermion) = %+.18e" % (detK, fermion))
        P("                                                +1/2 Tr log K (boson) = %+.18e" % boson)
        P("        det(I - uB + 2u^2 I)  = %.18f    -log det (Ihara)    = %+.18e" % (det_ih, ihara))
        P("        Ward factor 1 - 3u = %.18f ; Eisenstein response 3u/(1-3u) = %.18e" % (ward, 3*uu/ward))
        P("        ratio (Ihara term)/(fermion term) = %.15f" % (ihara/fermion))
P("  signs: the Ihara/path-integral term and the Grassmann term have the same sign (both -log det);")
P("  the commuting-boson term has the opposite sign and half the magnitude")

open(os.path.join(OUT, "164_path_integral_sign_vs_grassmann_action.txt"), "w").write("\n".join(lines) + "\n")
json.dump(rec, open(os.path.join(OUT, "164_path_integral_sign_vs_grassmann_action.json"), "w"), indent=1, default=str)
print("wrote _out/164_*")
