# Turok notebook 152 (2026-09-07) — copy of thesis receipt `06_alpha/sage/15_delta_against_the_gas.sage`; outputs in _out/ under this notebook's name.
# 152_delta_against_the_gas_degree_16.sage (2026-09-06)
# Tests whether the E_8 vacuum digits delta = sum c_k/240^k of Chapter 6 §6.4 are a
# chemical-potential quantity of the level-167 gas read at s_alpha (receipt 14).
#   (1) delta exactly: rational value, denominator, digit vector.
#   (2) delta as the shift of the charge conjugate to the scale nu = log b
#       (A(nu) = e^nu - (137+delta) nu - log det(I - e^-nu B); 137 - H = 122 = rhs slot g(-1)).
#   (3) ratios delta/occupation by sector, with algdep at degrees 1..8.
#   (4) lindep over the sector occupations, with a positive control (a known relation)
#       and the coefficient sizes of every returned vector.
#   (5) the Satake angles theta_a/pi of the fifteen B_2(167) eigenvalues at the place 2,
#       the exact Eisenstein value arccos(3/(2 sqrt2)) = i log sqrt2, the chemical potentials
#       (1/2)log 2 +/- i theta of Chapter 4 §4.5.2d, and lindep of the angles.
#   (6) the eight digits against the angles and against 240-powers.
# Stands on 06_alpha/sage/04, 14; 11_qm_brandt_arithmetic/sage/137; 07_mass_spectrum/sage/77.
# Output: _out/152_delta_against_the_gas_degree_16.{txt,json}
import json, os

RF = RealField(400)
lines = []
def P(s=""):
    print(s); lines.append(str(s))

B = matrix(ZZ, BrandtModule(167).hecke_matrix(2))
H = B.nrows()
cp = B.charpoly()
Qb = [f for f, m in cp.factor() if f.degree() == 12][0]
phi = (1 + RF(5).sqrt())/2
lam = [RF(3), 1/phi, -phi] + sorted([RF(r) for r in Qb.roots(RF, multiplicities=False)])
c_alpha = [1, -2, 16, -8, -97, 113, 35, -26]

delta_Q = sum(QQ(c_alpha[k]) / QQ(240)**(k+1) for k in range(8))
delta = RF(delta_Q)

def resolvent(bv): return sum(l/(bv - l) for l in lam)
bstar = RF(137)
for _ in range(200):
    bstar = RF(137) + resolvent(bstar) + delta

occ_e = RF(3)/(bstar - 3)
occ_g = sum(l/(bstar - l) for l in lam[1:3])
occ_w = sum(l/(bstar - l) for l in lam[3:])
occ_t = occ_e + occ_g + occ_w
s_alpha = ((bstar + (bstar**2 - 8).sqrt())/2).log()/RF(2).log()

P("(1) DELTA EXACTLY")
P("  c = %s" % c_alpha)
P("  delta = %s" % delta_Q)
P("  denominator = 240^8 = %s = %s" % (240**8, factor(240**8)))
P("  numerator = %s = %s" % (delta_Q.numerator(), factor(delta_Q.numerator())))
P("  delta (400 bit) = %.40f" % delta)
P("  1/240 = %.40f" % (RF(1)/240))
P("  delta - 1/240 = %.40f" % (delta - RF(1)/240))

P()
P("(2) DELTA AS THE SHIFT OF THE CHARGE CONJUGATE TO nu = log b")
P("  A(nu) = e^nu - (137 + delta) nu - log det(I - e^-nu B)")
P("       = -[ -z + log det(zI - B) + (122 + delta) log z ],  z = e^nu, 137 - H = %d" % (137 - H))
P("  Chapter 10 charge (06_alpha/sage/10) = 122 = rhs slot g(-1) = sigma_1 sigma_3 + 1 - H")
P("  the vacuum digits enter the action ONLY as 122 -> 122 + delta")
P("  b* = %.30f" % bstar)
P("  s_alpha = %.30f" % s_alpha)
P("  occupations at s_alpha: eisenstein %.30f | golden %.30f | wild %.30f" % (occ_e, occ_g, occ_w))
P("  total %.30f ; b* - 137 - delta %.30f" % (occ_t, bstar - 137 - delta))

P()
P("(3) RATIOS delta / (sector occupation), algdep degrees 1..8")
cands = [("total", occ_t), ("eisenstein", occ_e), ("golden", occ_g), ("wild", occ_w),
         ("s_alpha", s_alpha), ("2^-s", RF(2)**(-s_alpha))]
alg_rows = []
for name, v in cands:
    ratio = delta / v
    P("  delta/%-11s = %.30f" % (name, ratio))
    for d in range(1, 9):
        pol = algdep(ratio, d)
        hh = max(abs(cc) for cc in pol.coefficients())
        if hh < 10**6:
            P("     algdep deg %d: %s   (height %s)" % (d, pol, hh))
            alg_rows.append({"ratio": "delta/" + name, "deg": int(d), "poly": str(pol), "height": str(hh)})
    P("     max height over deg 1..8 = %s" % max(max(abs(cc) for cc in algdep(ratio, d).coefficients()) for d in range(1, 9)))

P()
P("(4) LINDEP OVER THE SECTOR OCCUPATIONS (400-bit input)")
def lindep_row(label, vec):
    v = pari([pari(RF(x)) for x in vec]).lindep()
    coeffs = [Integer(v[i]) for i in range(len(vec))]
    ht = max(abs(cc) for cc in coeffs)
    resid = sum(RF(coeffs[i])*RF(vec[i]) for i in range(len(vec)))
    P("  %-46s coeffs %s" % (label, coeffs))
    P("  %-46s height %s   residual %.3e" % ("", ht, abs(resid)))
    return {"label": label, "coeffs": [str(cc) for cc in coeffs], "height": str(ht), "residual": float(abs(resid))}

lin_rows = []
lin_rows.append(lindep_row("CONTROL [occ_e, occ_g, occ_w, occ_t]", [occ_e, occ_g, occ_w, occ_t]))
lin_rows.append(lindep_row("CONTROL [b*, 1, delta, occ_t]", [bstar, RF(1), delta, occ_t]))
lin_rows.append(lindep_row("[delta, occ_e, occ_g, occ_w, 1]", [delta, occ_e, occ_g, occ_w, RF(1)]))
lin_rows.append(lindep_row("[delta, occ_t, 1]", [delta, occ_t, RF(1)]))
lin_rows.append(lindep_row("[delta, occ_e, 1]", [delta, occ_e, RF(1)]))
lin_rows.append(lindep_row("[delta, s_alpha, 1]", [delta, s_alpha, RF(1)]))
lin_rows.append(lindep_row("[delta, log2, logphi, 1]", [delta, RF(2).log(), phi.log(), RF(1)]))
P("  every row containing both delta and 1 returns the rational relation 240^8 delta = %s" % delta_Q.numerator())
P("  so lindep with a constant column is vacuous here; the decisive test is block (7)")

P()
P("(5) SATAKE ANGLES AT THE PLACE 2 AND THE CHEMICAL POTENTIALS")
CF = ComplexField(400)
half_log2 = RF(2).log()/2
P("  arccos(3/(2 sqrt2)) = i * %.30f" % CF(RF(3)/(2*RF(2).sqrt())).arccos().imag())
P("  log sqrt2           =   %.30f" % half_log2)
P("  |difference|        = %.3e" % abs(CF(RF(3)/(2*RF(2).sqrt())).arccos().imag() - half_log2))
P("  Eisenstein mu = (1/2)log2 -/+ (1/2)log2 = (log 2, 0) = (%.15f, 0)" % RF(2).log())
P("  %-30s %-26s %-26s" % ("lambda", "theta/pi", "mu = (1/2)log2 + i theta"))
ang = []
for l in lam:
    a = l/(2*RF(2).sqrt())
    if abs(a) <= 1:
        th = a.arccos()
        P("  %+.24f  %.22f   %.12f + %.12f i" % (l, th/RF.pi(), half_log2, th))
        ang.append(th/RF.pi())
    else:
        th = CF(a).arccos()
        P("  %+.24f  %.22f i (non-tempered)   %.12f , %.12f" % (l, th.imag()/1, half_log2 - th.imag(), half_log2 + th.imag()))
P("  count of tempered angles = %d" % len(ang))
lin_rows.append(lindep_row("[theta_a/pi for the 14 cuspidal, 1]", ang + [RF(1)]))
lin_rows.append(lindep_row("[sum theta_a/pi, 1]", [sum(ang), RF(1)]))
P("  sum_a theta_a/pi (cuspidal) = %.30f" % sum(ang))

P()
P("(6) THE DIGITS AGAINST THE ANGLES AND AGAINST 240-POWERS")
P("  sum c_k = %d ; sum c_k^2 = %d" % (sum(c_alpha), sum(cc**2 for cc in c_alpha)))
lin_rows.append(lindep_row("[delta, angles(4 largest), 1]", [delta] + ang[:4] + [RF(1)]))
for k in range(8):
    P("  c_%d/240^%d = %.30f" % (k+1, k+1, RF(c_alpha[k])/RF(240)**(k+1)))
P("  partial sums of delta:")
ps = RF(0)
for k in range(8):
    ps += RF(c_alpha[k])/RF(240)**(k+1)
    P("    after c_%d: %.30f   (b* - 137 - occ = %.30f)" % (k+1, ps, bstar - 137 - occ_t))

P()
P("(7) THE MINIMAL POLYNOMIAL OF alpha^-1")
Rz.<z> = PolynomialRing(QQ)
Pz = Rz(cp)
Fz = (z - QQ(122) - delta_Q)*Pz - z*Pz.derivative()
Fz = Fz / Fz.leading_coefficient()
Fzi = (Fz * QQ(240)**8).change_ring(ZZ) if (Fz * QQ(240)**8).denominator() == 1 else Fz
P("  Banach equation (z - 122 - delta) P(z) = z P'(z), P = charpoly(B_2(167))")
P("  degree = %d" % Fz.degree())
P("  content-cleared integer polynomial F(z):")
Fint = Fz.numerator() if hasattr(Fz, 'numerator') else Fz
den = lcm([QQ(cc).denominator() for cc in Fz.coefficients()])
Fint = (Fz*den).change_ring(ZZ)
Fint = Fint // gcd(Fint.coefficients())
P("    %s" % Fint)
P("  factorization over Q: %s" % Fint.factor())
P("  irreducible = %s" % Fint.is_irreducible())
rr = [RF(r) for r in Fint.roots(RF, multiplicities=False)]
P("  real roots: %s" % ["%.20f" % r for r in rr])
near = min(rr, key=lambda r: abs(r - bstar))
P("  root nearest b*: %.30f" % near)
P("  |root - b*| = %.3e" % abs(near - bstar))
P("  => alpha^-1 is an algebraic number of degree %d over Q" % Fint.degree())
Fz0 = (z - QQ(122))*Pz - z*Pz.derivative()
den0 = lcm([QQ(cc).denominator() for cc in Fz0.coefficients()])
F0 = (Fz0*den0).change_ring(ZZ); F0 = F0 // gcd(F0.coefficients())
P("  delta = 0 (geometry only): %s" % F0)
P("    factorization: %s" % F0.factor())
P("    irreducible = %s ; degree %d" % (F0.is_irreducible(), F0.degree()))
r0 = [RF(r) for r in F0.roots(RF, multiplicities=False)]
n0 = min(r0, key=lambda r: abs(r - RF("137.031867026725507230366929434240")))
P("    root nearest the delta=0 fixed point: %.30f" % n0)
P("  delta in Q and b* algebraic of degree %d: delta = q * occ_X for q in Q would force occ_X rational" % Fint.degree())
P("  occ_e = 3/(b*-3), occ_g = (2-b*)/(b*^2+b*-1), occ_w = occ_t - occ_e - occ_g are all in Q(b*)")
minp_occ_e = RF(occ_e).algebraic_dependency(16)
P("  algdep(occ_e, 16) = %s" % minp_occ_e)
P("    degree %d, irreducible %s" % (minp_occ_e.degree(), minp_occ_e.is_irreducible()))
P("  algdep(occ_t, 16) = %s" % RF(occ_t).algebraic_dependency(16))
P("  algdep(delta/occ_t, 16) = %s" % RF(delta/occ_t).algebraic_dependency(16))

os.makedirs("_out", exist_ok=True)
open("_out/152_delta_against_the_gas_degree_16.txt", "w").write("\n".join(lines) + "\n")
json.dump({"minpoly_alpha_inv": str(Fint), "minpoly_alpha_inv_degree": int(Fint.degree()), "minpoly_irreducible": bool(Fint.is_irreducible()), "delta_exact": str(delta_Q), "beta_star": str(bstar), "s_alpha": str(s_alpha),
           "occ": {"eisenstein": str(occ_e), "golden": str(occ_g), "wild": str(occ_w), "total": str(occ_t)},
           "algdep": alg_rows, "lindep": lin_rows,
           "theta_over_pi_cuspidal": [str(a) for a in ang]},
          open("_out/152_delta_against_the_gas_degree_16.json", "w"), indent=1)
