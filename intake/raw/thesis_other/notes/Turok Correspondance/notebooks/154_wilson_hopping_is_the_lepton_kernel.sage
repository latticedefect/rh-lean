# Turok notebook 154 (2026-09-07) — copy of thesis receipt `10_sm_lagrangian/sage/12_wilson_hopping_is_the_lepton_kernel.sage`; outputs in _out/ under this notebook's name.
# 154_wilson_hopping_is_the_lepton_kernel.sage (2026-09-06)
# The Chapter 10 §10.3 Wilson-Dirac sector against the lepton kernel K = I - uB of
# cell_action_lepton_audit.md.
#   (1) K = I - uB = (1 - 3u)I + u L exactly, L = 3I - B the Chapter 10 §10.2.1 Laplacian,
#       over QQ[u], at p = 167, 263, 349.
#   (2) the hopping polynomial det(I - kappa B) = kappa^H P(1/kappa); its roots are 1/lambda;
#       smallest positive root = critical hopping kappa_c.
#   (3) Wilson bare mass a*m = (1/kappa - 1/kappa_c)/2 at kappa = 1/x for the leptons,
#       the alpha saddle and the photon.
#   (4) kappa_c on the Brandt graph vs Chapter 10 §10.3.2 kappa_c = 1/(2 d r) = 1/24.
#   (5) the Wilson mass operator of experiments/sage/ch13_engagements/142: M_W(lambda) prop (3 - lambda);
#       spectrum of L = 3I - B = H_0 at 167.
#   (6) P(z) = z^H det(I - B/z) over QQ[z].
# Stands on: 10_sm_lagrangian/chapter.md §10.2.1, §10.3.1-2 and its receipts
#   experiments/sage/ch13_engagements/131_goldstone_wilson_dirac_assembly.sage,
#   142_wilson_dirac_geodesic_selector.sage; experiments/sage/cell_action_lepton_audit_check.sage;
#   experiments/sage/lepton_banach_chemical_ricci.sage; 07_mass_spectrum/sage/77.
# Output: _out/154_wilson_hopping_is_the_lepton_kernel.{txt,json}

import json, os

RF = RealField(300)
lines = []
def P(s=""):
    print(s); lines.append(str(s))
rec = {}

levels = [167, 263, 349]
Ru = PolynomialRing(QQ, 'u')
u = Ru.gen()

P("(1) K = I - uB = (1 - 3u) I + u L,  L = 3I - B")
for p in levels:
    B = matrix(ZZ, BrandtModule(p).hecke_matrix(2))
    Hd = B.nrows()
    L = 3 * identity_matrix(ZZ, Hd) - B
    K1 = identity_matrix(Ru, Hd) - u * B.change_ring(Ru)
    K2 = (1 - 3 * u) * identity_matrix(Ru, Hd) + u * L.change_ring(Ru)
    rowsB = sorted(set([sum(B[i, j] for j in range(Hd)) for i in range(Hd)]))
    rowsL = sorted(set([sum(L[i, j] for j in range(Hd)) for i in range(Hd)]))
    P("  p = %d  H = %d  K1 == K2: %s  row sums of B: %s  row sums of L: %s"
      % (p, Hd, K1 == K2, rowsB, rowsL))
    rec["K_affine_%d" % p] = bool(K1 == K2)

P()
P("(2) THE HOPPING POLYNOMIAL det(I - kappa B) AND ITS CRITICAL VALUE")
Rk = PolynomialRing(QQ, 'k')
kk = Rk.gen()
for p in levels:
    B = matrix(ZZ, BrandtModule(p).hecke_matrix(2))
    Hd = B.nrows()
    Dk = (identity_matrix(Rk, Hd) - kk * B.change_ring(Rk)).det()
    Rz = PolynomialRing(QQ, 'z')
    zz = Rz.gen()
    Pz = B.charpoly()(zz)
    rev = Rk(sum(Pz.list()[j] * kk**(Hd - j) for j in range(Hd + 1)))
    roots_real = sorted([RF(r) for r in Dk.roots(RF, multiplicities=False)])
    pos = [r for r in roots_real if r > 0]
    lam = sorted([RF(r) for r in B.charpoly().roots(RF, multiplicities=False)])
    P("  p = %d : det(I - kappa B) == kappa^H P(1/kappa): %s" % (p, Dk == rev))
    P("    lambda_max = %.24f   (Perron / Eisenstein)" % max(lam))
    P("    smallest positive root of det(I - kappa B) = %.24f" % min(pos))
    P("    1/3 = %.24f ; equal to 1e-40: %s"
      % (RF(1) / 3, bool(abs(min(pos) - RF(1) / 3) < RF(10)**(-40))))
    P("    kappa_c = 1/(q+1) = 1/n_c = 1/3 ; 3 is an exact eigenvalue: %s"
      % bool(B.charpoly()(3) == 0))
    rec["kappa_c_%d" % p] = str(min(pos))
    rec["lambda_max_%d" % p] = str(max(lam))

P()
P("(3) WILSON BARE MASS a*m = (1/kappa - 1/kappa_c)/2 AT kappa = 1/x")
rows = [("photon", RF(3)),
        ("electron anchor", RF(1)),
        ("alpha saddle z*", RF("137.035999083999996628335793502629")),
        ("muon", RF("206.768282708467182829")),
        ("tau", RF("3477.228275323682282760"))]
P("  %-18s %20s %20s %18s %18s" % ("mode", "x", "kappa = 1/x", "kappa/kappa_c=3u", "a*m=(x-3)/2"))
for nm, xv in rows:
    P("  %-18s %20.12f %20.15f %18.15f %18.12f"
      % (nm, xv, 1 / xv, 3 / xv, (xv - 3) / 2))
    rec["wilson_%s" % nm.replace(" ", "_")] = {"x": str(xv), "kappa": str(1 / xv),
                                               "kappa_over_kappa_c": str(3 / xv),
                                               "am": str((xv - 3) / 2)}
P("  a*m = 0 exactly at x = 3 (kappa = kappa_c), which is s = 1 in x = 2^s + 2^{1-s}")

P()
P("(4) THE TWO CRITICAL HOPPINGS")
P("  Chapter 10 §10.3.2 free 4d Wilson: kappa_c = 1/(2 d r) = 1/(2*4*3) = 1/24 = 1/(2 Z_A) = %.12f"
  % float(RF(1) / 24))
P("  Brandt graph:                      kappa_c = 1/(q+1) = 1/n_c = 1/3 = %.12f" % float(RF(1) / 3))
P("  ratio (1/3)/(1/24) = 8 = rank(E_8) = 2 Z_A / n_c : %s" % bool(Rational(1)/3 / (Rational(1)/24) == 8))
rec["kappa_c_free_4d"] = str(Rational(1)/24)
rec["kappa_c_ratio"] = str(Rational(1)/3 / (Rational(1)/24))

P()
P("(5) THE WILSON MASS OPERATOR L = 3I - B = H_0 AT p = 167")
B = matrix(ZZ, BrandtModule(167).hecke_matrix(2))
lam167 = sorted([RF(r) for r in B.charpoly().roots(RF, multiplicities=False)])
P("  %22s %22s %22s" % ("lambda", "3 - lambda", "n_c(3-lambda)/2"))
for l in sorted(lam167, reverse=True):
    P("  %22.15f %22.15f %22.15f" % (l, 3 - l, 3 * (3 - l) / 2))
P("  min(3-lambda) = %.15f (the photon)  max = %.15f" % (min(3 - l for l in lam167), max(3 - l for l in lam167)))
rec["L_spectrum_167"] = [str(3 - l) for l in sorted(lam167, reverse=True)]

P()
P("(6) P(z) = z^H det(I - B/z)")
Rz2 = PolynomialRing(QQ, 'z')
z2 = Rz2.gen()
Bq = B.change_ring(Rz2.fraction_field())
detK = (identity_matrix(Rz2.fraction_field(), 15) - Bq / z2).det()
P("  z^15 det(I - B/z) - charpoly(B)(z) = %s" % Rz2(z2**15 * detK - B.charpoly()(z2)))

os.makedirs("_out", exist_ok=True)
open("_out/154_wilson_hopping_is_the_lepton_kernel.txt", "w").write("\n".join(lines) + "\n")
json.dump(rec, open("_out/154_wilson_hopping_is_the_lepton_kernel.json", "w"), indent=1)
