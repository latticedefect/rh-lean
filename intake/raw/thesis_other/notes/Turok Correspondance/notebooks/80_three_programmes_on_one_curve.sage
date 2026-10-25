r"""
80_three_programmes_on_one_curve.sage

Locating Turok, Hartnoll-Yang and this framework on the modular curve.

  Hartnoll-Yang's BKL billiard domain is half the fundamental domain of PSL(2,Z)
  on H^2 (their own words). That domain has exactly two orbifold corners: the
  elliptic points tau = i (order 2) and tau = rho (order 3), with j = 1728 and 0.

  Turok's cosmologies a(eta) = alpha sn(beta eta, m) are elliptic curves, i.e.
  POINTS of that domain. His modulus equation (1+m)^2/m = x at his two special
  values gives m = -1 and m = exp(i pi/3), i.e. tau = i and tau = rho.

  This checks: (1) the elliptic points of X(1) and their j-values; (2) Turok's
  moduli and where they land; (3) that X_0(167) is a degree-(p+1) cover on which
  BOTH elliptic points unfold (nu_2 = nu_3 = 0, forced by 167 = 11 mod 12);
  (4) that both reduce to supersingular j at 167 (Deuring).

2026-09-04.
"""

import json
out = {}
C = ComplexField(160)

print("=== 1. the elliptic points of X(1) = Hartnoll-Yang's billiard domain ===")
G1 = Gamma0(1)
print("  nu_2, nu_3 of Gamma(1) :", G1.nu2(), G1.nu3())
ji = C(elliptic_j(C(0, 1)))
jr = C(elliptic_j(C(1) / 2 + C(0, 1) * C(3).sqrt() / 2))
print("  j(i)   =", ji.real().str(digits=12), "  (1728)")
print("  j(rho) =", jr.abs().str(digits=6), "  (0, to numerical precision)")
out['X1'] = {'nu2': int(G1.nu2()), 'nu3': int(G1.nu3()),
             'j_i': ji.real().str(digits=20), 'j_rho_abs': jr.abs().str(digits=6)}

print()
print("=== 2. Turok's two special cosmologies, from his modulus equation ===")
Rm = PolynomialRing(QQ, 'm'); m = Rm.gen()
tk = []
for nm, xv in [('flat, x = 0', QQ(0)), ('x = 3', QQ(3))]:
    rts = ((1 + m)**2 - xv * m).roots(ring=QQbar, multiplicities=False)
    print("  %-12s (1+m)^2 - %s m = 0  ->  m = %s" % (nm, xv, [str(C(r)) for r in rts]))
    tk.append({'case': nm, 'x': str(xv), 'm': [str(C(r)) for r in rts]})
print("  m = -1          -> lemniscatic, tau = i   -> j = 1728")
print("  m = exp(i pi/3) -> hexagonal,   tau = rho -> j = 0")
print("  => Turok's two special cosmologies ARE the two elliptic points of X(1).")
print("  and this is one condition read twice: j = 0 and 1728 are the only curves")
print("  with EXTRA AUTOMORPHISMS, which is exactly what an elliptic point is.")
out['turok'] = tk

print()
print("=== 3. X_0(167): the cover on which the corners unfold ===")
G0 = Gamma0(167)
print("  index [Gamma(1) : Gamma_0(167)] :", G0.index(), " = p + 1")
print("  genus X_0(167)                  :", G0.genus())
print("  nu_2, nu_3 of Gamma_0(167)      :", G0.nu2(), G0.nu3(), "  <- both zero")
print("  167 mod 12                      :", 167 % 12, "  (= 11 forces nu_2 = nu_3 = 0)")
print("  Legendre (-1/167), (-3/167)     :", legendre_symbol(-1, 167), legendre_symbol(-3, 167))
out['cover'] = {'index': int(G0.index()), 'genus': int(G0.genus()),
                'nu2': int(G0.nu2()), 'nu3': int(G0.nu3()), 'p_mod_12': int(167 % 12)}

print()
print("=== 4. and both corners reduce to supersingular cells (Deuring) ===")
Fp2 = GF(167**2, 'w')
ss = []
for nm, jv in [('j = 1728', Integer(1728) % 167), ('j = 0', 0)]:
    E = EllipticCurve(Fp2, j=Fp2(jv))
    print("  %-10s -> j mod 167 = %3d   supersingular : %s" % (nm, jv, E.is_supersingular()))
    ss.append({'case': nm, 'j_mod_p': int(jv), 'supersingular': bool(E.is_supersingular())})
out['reduction'] = ss

print()
print("=== summary: three programmes, three levels, one curve ===")
print("  Turok            : two POINTS of X(1)          (j = 1728 and 0)")
print("  Hartnoll-Yang    : the DOMAIN X(1) itself      (half of it, as a billiard)")
print("  this framework   : the degree-168 COVER X_0(167), where those points")
print("                     unfold (nu_2 = nu_3 = 0) and reduce to the two")
print("                     special supersingular cells.")

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/80_three_programmes_on_one_curve.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
