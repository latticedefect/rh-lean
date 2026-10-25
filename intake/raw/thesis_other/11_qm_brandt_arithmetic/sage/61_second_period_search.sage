r"""
61_second_period_search.sage

Our complex-time plane has ONE period, 2 pi i / log q -- a cylinder.
Turok's a(eta) = alpha sn(beta eta, m) lives on a TORUS (two periods), and the
second period is what carries T_dS and the Euclidean action.
This asks where a second period could come from on our side.

  (1) the cylinder, stated: u = q^-s identifies the s-cylinder with C^*, and
      zeta^-1 is a POLYNOMIAL in u -- so the zeta lives on P^1, not a torus.
  (2) J_0(167): its simple factors, their dimensions and coefficient fields.
      Does the golden pair sit on a 2-dimensional factor over Q(sqrt5)?
  (3) the period lattice of the modular abelian varieties / elliptic factors:
      is there a genuine rank-2 lattice, and what is its ratio tau?
  (4) the two CM cells (j = 1728 Gaussian, j = 0 Eisenstein) as elliptic curves
      over Q: their period lattices, and Turok's constants C, D (2022a eq 5, fn 26).

2026-09-04.
"""

import json
out = {}
R = RealField(120)

q = 2
print("=== 1. the cylinder ===")
print("  u = q^-s  =>  s-plane mod 2 pi i/log q  ==  C^*  (u-coordinate)")
print("  period 2 pi i / log 2 =", (2 * R.pi() / R(2).log()).str(digits=18), "i")
M = BrandtModule(167)
B = M.hecke_matrix(2)
n = B.nrows()
Ru = PolynomialRing(QQ, 'u'); u = Ru.gen()
zinv = (identity_matrix(Ru, n) - B.change_ring(Ru) * u + q * u**2 * identity_matrix(Ru, n)).det()
print("  zeta^-1 is a polynomial in u of degree", zinv.degree(), "-> lives on P^1, genus 0.")
print("  A torus needs a genus-1 (or higher) curve. The zeta alone cannot supply one.")
out['zeta_degree'] = int(zinv.degree())

# ------------------------------------------- 2. the Jacobian J_0(167)
print()
print("=== 2. J_0(167) and its simple factors ===")
J = J0(167)
print("  dim J_0(167) =", J.dimension(), "  (= genus X_0(167))")
D = J.decomposition()
print("  number of simple isogeny factors:", len(D))
facs = []
for A in D:
    d = A.dimension()
    try:
        f = A.newform()
        Kf = f.hecke_eigenvalue_field()
        a2 = f[2]
        print("    factor dim %-3d  coeff field %-28s  a_2 = %s" % (d, Kf, a2))
        facs.append({'dim': int(d), 'field': str(Kf), 'a2': str(a2)})
    except Exception as e:
        print("    factor dim %-3d  (newform data: %s)" % (d, e))
        facs.append({'dim': int(d), 'field': '?', 'a2': '?'})
out['J0_167'] = {'dim': int(J.dimension()), 'factors': facs}

# ---------------------------- 3. period lattice of the modular factors
print()
print("=== 3. period lattices ===")
S = CuspForms(Gamma0(167), 2)
print("  dim S_2(Gamma0(167)) =", S.dimension())
NF = Newforms(Gamma0(167), 2, names='a')
print("  Galois orbits of newforms:", len(NF))
lat = []
for f in NF:
    Kf = f.hecke_eigenvalue_field()
    d = Kf.degree()
    print("    orbit: coeff field %-30s degree %d   a_2 = %s" % (Kf, d, f[2]))
    lat.append({'field': str(Kf), 'degree': int(d), 'a2': str(f[2])})
    if d == 1:
        E = EllipticCurve_from_j(QQ(0))  # placeholder, replaced below
out['newform_orbits'] = lat

# is the degree-2 orbit the golden one?
print()
print("  golden test: does any orbit have a_2 satisfying x^2 + x - 1 = 0?")
for f in NF:
    a2 = f[2]
    Kf = f.hecke_eigenvalue_field()
    if Kf.degree() == 2:
        mp = a2.minpoly()
        print("    degree-2 orbit, minpoly(a_2) =", mp, "  is x^2+x-1?", mp == mp.parent()([-1, 1, 1]))
        out['golden_orbit_minpoly'] = str(mp)

# ------------------------------- 4. the two CM cells as elliptic curves
print()
print("=== 4. the two CM cells over Q, and their period lattices ===")
for name, jv in [('Gaussian  j=1728 (CM by Z[i])', QQ(1728)), ('Eisenstein j=0 (CM by Z[w])', QQ(0))]:
    E = EllipticCurve_from_j(jv)
    Emin = E.global_minimal_model()
    per = Emin.period_lattice()
    b = per.basis(prec=120)
    w1, w2 = b[0], b[1]
    tau = ComplexField(120)(w2 / w1)
    print("  %s" % name)
    print("     curve      :", Emin)
    print("     w1         :", w1)
    print("     w2         :", w2)
    print("     tau = w2/w1:", tau)
    print("     |tau|      :", abs(tau))
    out.setdefault('cm_cells', []).append(
        {'name': name, 'curve': str(Emin), 'w1': str(w1), 'w2': str(w2), 'tau': str(tau)})

# Turok's constants (2022a eq 5, fn 26)
print()
print("=== Turok's C and D against the lemniscatic periods ===")
Kh = R(elliptic_kc(0.5))
G4 = gamma(R(1) / 4)
C_T = 8 * Kh / R(3).sqrt()
D_T = R(2)**(R(1) / 4) * G4**2 / (R(3)**(R(3) / 4) * R.pi())
print("  K(1/2)                 :", Kh.str(digits=18))
print("  Gamma(1/4)^2/(4 sqrt pi):", (G4**2 / (4 * R.pi().sqrt())).str(digits=18), " (= K(1/2)?)")
print("  C = 8K(1/2)/sqrt3      :", C_T.str(digits=18))
print("  D = 2^(1/4)G(1/4)^2/(3^(3/4) pi) :", D_T.str(digits=18))
print("  our Ihara period 2pi/log2        :", (2 * R.pi() / R(2).log()).str(digits=18))
print("  ratio (2pi/log2)/C     :", ((2 * R.pi() / R(2).log()) / C_T).str(digits=12))
out['turok_constants'] = {'C': C_T.str(digits=25), 'D': D_T.str(digits=25),
                          'ihara_period': (2 * R.pi() / R(2).log()).str(digits=25),
                          'ratio': ((2 * R.pi() / R(2).log()) / C_T).str(digits=20)}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/61_second_period_search.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
