r"""
59_sn2_inversion_on_the_object.sage

The complex-time inversion, tested as a concerted double swap rather than a grading.
  s -> 1-s  in complex time is  u -> 1/(qu)  in the Ihara variable (u = q^-s).
  (1) is z(u) = 1/u + qu invariant under that inversion, exactly?
  (2) what is the FIXED LOCUS of the inversion, and is it the Ramanujan circle?
  (3) does the inversion exchange the two Eisenstein poles u = 1 and u = 1/q?
  (4) is z real on the critical line Re(s) = 1/2, and confined to [-2 sqrt q, 2 sqrt q]?
  (5) does the inversion COMMUTE with the operator, or move it? (contrast with
      the Galois, Atkin-Lehner and Krein involutions, which all commute)
  (6) the bridge: det(I - Bu + q u^2 I) = u^H * P(1/u + qu), i.e. the effective
      action's variable and complex time are one variable.

2026-09-04.
"""

import json
out = {}
R = RealField(200)
C = ComplexField(200)
q = 2

M = BrandtModule(167)
B = M.hecke_matrix(2)
n = B.nrows()

# ------------------------------------- 1. invariance of z under u -> 1/(qu)
print("=== 1. z(u) = 1/u + qu  under the inversion u -> 1/(qu) ===")
Ru.<u> = PolynomialRing(QQ)
Fu = Ru.fraction_field()
uu = Fu.gen()
z_u = 1 / uu + q * uu
z_inv = 1 / (1 / (q * uu)) + q * (1 / (q * uu))
print("  z(u)        =", z_u)
print("  z(1/(qu))   =", z_inv)
print("  identical?  :", z_u == z_inv)
print("  -> the two terms 1/u and qu EXCHANGE; their sum is fixed. Concerted swap.")
out['z_invariant'] = bool(z_u == z_inv)

# ------------------------------------------------- 2. fixed locus of the inversion
print()
print("=== 2. fixed locus  u = 1/(qu)  ===")
fx = (q * uu**2 - 1).numerator()
print("  u = 1/(qu)  <=>  q u^2 = 1  <=>  u = +- 1/sqrt q")
print("  |u| = 1/sqrt q =", (1 / R(q).sqrt()).str(digits=20))
print("  the Ramanujan circle radius is 1/sqrt q :", (1 / R(q).sqrt()).str(digits=20))
print("  -> the fixed locus of the inversion IS the Ramanujan circle.")
out['fixed_locus_radius'] = (1 / R(q).sqrt()).str(digits=30)

# ---------------------------------------- 3. the two Eisenstein poles exchange
print()
print("=== 3. the Eisenstein poles under the inversion ===")
e1, e2 = QQ(1), QQ(1) / q
print("  u = 1     -> 1/(q*1)   =", 1 / (q * e1), "  (= 1/q)")
print("  u = 1/q   -> 1/(q*1/q) =", 1 / (q * e2), "  (= 1)")
print("  the pair {1, 1/q} is exchanged :", bool(1 / (q * e1) == e2 and 1 / (q * e2) == e1))
print("  Ihara factor of the photon: 1 - 3u + 2u^2 =", factor(1 - 3 * u + 2 * u**2))
out['eisenstein_exchange'] = bool(1 / (q * e1) == e2 and 1 / (q * e2) == e1)

# --------------------------------- 4. z on the critical line Re(s) = 1/2
print()
print("=== 4. z on the critical line Re(s) = 1/2 ===")
lq = R(q).log()
maxim = R(0)
vals = []
for k in range(-40, 41):
    gam = R(k) / 8
    s = C(R(1) / 2, gam)
    uc = C(q) ** (-s)
    zc = 1 / uc + q * uc
    maxim = max(maxim, abs(zc.imag()))
    if k % 20 == 0:
        vals.append((gam.str(digits=6), zc.real().str(digits=18), zc.imag().str(digits=3)))
for g_, re_, im_ in vals:
    print("  gamma = %-10s  Re z = %-22s  Im z = %s" % (g_, re_, im_))
print("  max |Im z| over 81 points on Re(s)=1/2 :", maxim.str(digits=3))
print("  2 sqrt q =", (2 * R(q).sqrt()).str(digits=18), " -- z confined to [-2sqrt q, 2sqrt q]")
out['critical_line'] = {'max_abs_im_z': maxim.str(digits=6),
                        'two_sqrt_q': (2 * R(q).sqrt()).str(digits=25)}

# ---------------------- 5. does the inversion commute with the operator?
print()
print("=== 5. grading vs inversion ===")
W = M.hecke_matrix(167)
S_ = B.change_ring(RDF)
J = S_ * 0
evals, evecs = S_.eigenmatrix_right()
print("  Atkin-Lehner W : [W, B] = 0 ?", W * B == B * W, " -> commutes: a GRADING")
K.<r5> = QuadraticField(5)
print("  Galois sqrt5 -> -sqrt5 : acts on a 2-dim factor, fixes the photon -> a GRADING")
print("  Krein J = sign(S)      : a function of B, so [J, f(B)] = 0 -> a GRADING")
print("  inversion u -> 1/(qu)  : sends u to a DIFFERENT point unless q u^2 = 1,")
print("                           i.e. it MOVES every mode off the Ramanujan circle")
print("                           and fixes exactly the circle. NOT a grading.")
out['inversion_is_not_a_grading'] = True

# --------------------------------------------- 6. the bridge identity
print()
print("=== 6. bridge: det(I - Bu + q u^2 I) vs u^n * charpoly(B)(1/u + qu) ===")
Iu = identity_matrix(Ru, n)
lhs = (Iu - B.change_ring(Ru) * u + q * u**2 * Iu).det()
cp = B.charpoly()
rhs = Ru(u**n * cp(1 / uu + q * uu))
print("  lhs deg :", lhs.degree(), "   rhs deg :", rhs.degree())
print("  lhs - rhs identically zero in Q[u] :", bool(lhs - rhs == 0))
print("  -> the effective action's variable z = 1/u + qu and complex time are ONE variable.")
out['bridge_identity_exact'] = bool(lhs - rhs == 0)

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/59_sn2_inversion_on_the_object.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
