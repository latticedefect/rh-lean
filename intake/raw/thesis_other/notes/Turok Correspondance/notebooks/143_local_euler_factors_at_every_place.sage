# Turok notebook 143 (2026-09-07) — copy of thesis receipt `13_engagements_open_conclusions/sage/01_local_euler_factors_and_the_adelic_lift.sage`; outputs in _out/ under this notebook's name.
#!/usr/bin/env sage
"""
01 — the local Euler factors of B_q(167) at q = 2,3,5,7,11,13, and the two determinants.
Date: 2026-09-07.

Extends: experiments/sage/ch13_engagements/22_framework_Lfunctions_critical_line.sage (local RH
per Euler factor), 23_local_to_global_bridge.sage (approximate functional equation),
10_sm_lagrangian/sage/13_ihara_variable_is_the_fugacity.sage (Bass identity at 167/263/349),
11_qm_brandt_arithmetic/sage/163 (pencil vs linear determinant).

Computes
(1) charpoly(B_q(p)) = (T - (q+1)) * charpoly(T_q | S_2(Gamma_0(p))) exactly, q = 2..13, p = 167.
(2) the pencil det(I - u B_q + q u^2 I) = (1-u)(1-qu) prod_f (1 - a_f(q) u + q u^2), exact in Q[u].
(3) the linear determinant det(I - u B_2) = (1-3u) prod_f (1 - a_f(2) u), exact in Q[u].
(4) numerical: pencil at u = 2^-s against the product of the actual p=2 Euler factors of
    zeta(s)zeta(s-1) and the fourteen L(f,s) from the q-expansions, s = 2, 3.
(5) the same identity at the other three levels.
"""
from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s); LINES.append(str(s))

R = PolynomialRing(QQ, 'u'); u = R.gen()
T = PolynomialRing(QQ, 'T').gen()
rec = {}

P("=" * 78)
P("01  LOCAL EULER FACTORS OF B_q(167) AND THE TWO DETERMINANTS")
P("=" * 78)

# ---------------------------------------------------------------- (1) and (2)
p = 167
QS = [2, 3, 5, 7, 11, 13]
M = ModularSymbols(p, 2, sign=1).cuspidal_subspace()
rec["pencil_at_q"] = {}
P()
P("(1)(2) charpoly(B_q(167)) = (T - (q+1)) * charpoly(T_q | S_2), and the pencil factorisation")
P("   q    H   dim S_2   eisen split   charpoly match   pencil == (1-u)(1-qu)*prod_f(1-a_f u+q u^2)")
P("   " + "-" * 88)
for q in QS:
    B = BrandtModule(p).hecke_matrix(q)
    H = B.nrows()
    cp = B.charpoly('T')
    quo, remd = cp.quo_rem(T - (q + 1))
    eis_ok = bool(remd == 0)
    cusp = M.hecke_matrix(q).charpoly('T')
    cp_ok = bool(quo == cusp)
    I = identity_matrix(ZZ, H)
    pencil = (I - u * B + q * u**2 * I).det()
    d = quo.degree()
    rhs = (1 - u) * (1 - q * u) * (u**d) * quo((1 + q * u**2) / u)
    pen_ok = bool(R(pencil) == R(rhs))
    P("  %2d  %3d   %5d      %-6s        %-6s          %-6s" %
      (q, H, cusp.degree(), eis_ok, cp_ok, pen_ok))
    rec["pencil_at_q"][str(q)] = {"H": int(H), "dim_S2": int(cusp.degree()),
                                  "eisenstein_splits": eis_ok,
                                  "charpoly_equals_hecke": cp_ok,
                                  "pencil_factorises": pen_ok,
                                  "pencil_degree": int(pencil.degree())}

# --------------------------------------------------------------------- (3)
P()
P("(3) the LINEAR determinant at q = 2: det(I - u B_2(167)) = (1 - 3u) prod_f (1 - a_f(2) u)")
B2 = BrandtModule(p).hecke_matrix(2)
H = B2.nrows()
cp2 = B2.charpoly('T')
quo2 = cp2.quo_rem(T - 3)[0]
lin = (identity_matrix(ZZ, H) - u * B2).det()
lin_rhs = (1 - 3 * u) * (u**quo2.degree()) * quo2(1 / u)
P("   det(I - uB) == (1-3u) * u^14 * Q_cusp(1/u) : %s" % bool(R(lin) == R(lin_rhs)))
P("   det(I - uB) = %s" % R(lin))
P("   the Verschiebung q u^2 is ABSENT: pencil - linear (as polynomials) has degree %d"
  % ((identity_matrix(ZZ, H) - u * B2 + 2 * u**2 * identity_matrix(ZZ, H)).det() - lin).degree())
rec["linear_factorises"] = bool(R(lin) == R(lin_rhs))
rec["linear_det_coeffs"] = [int(c) for c in R(lin).list()]

# --------------------------------------------------------------------- (4)
P()
P("(4) NUMERICAL: pencil(u = 2^-s) vs the actual p=2 Euler factors of zeta(s)zeta(s-1) prod_f L(f,s)")
CF = ComplexField(120)
RFp = RealField(120)
forms = Newforms(p, 2, names='a')
a2_list = []
for f in forms:
    K = f.hecke_eigenvalue_field()
    a2 = f[2]
    if K.degree() == 1:
        a2_list.append(CF(a2))
    else:
        for emb in K.complex_embeddings(120):
            a2_list.append(CF(emb(a2)))
P("   newform orbits at 167: %s   total embeddings: %d"
  % ([f.hecke_eigenvalue_field().degree() for f in forms], len(a2_list)))
rec["a2_embeddings"] = len(a2_list)
rows = []
for s in [2, 3]:
    uu = CF(2)**(-s)
    pen = CF(1)
    for lam in B2.eigenvalues():
        pen *= (1 - CF(lam) * uu + 2 * uu**2)
    eul = (1 - uu) * (1 - 2 * uu)
    for a2 in a2_list:
        eul *= (1 - a2 * uu + 2 * uu**2)
    diff = abs(pen - eul)
    P("   s = %d : pencil = %s" % (s, RealField(60)(pen.real())))
    P("            Euler  = %s   |diff| = %.3e" % (RealField(60)(eul.real()), float(diff)))
    rows.append({"s": int(s), "pencil": str(pen.real()), "euler": str(eul.real()),
                 "abs_diff": float(diff)})
rec["numeric_place_two"] = rows

# --------------------------------------------------------------------- (5)
P()
P("(5) the same pencil identity at the four levels, q = 2")
rec["levels"] = {}
for pp in [167, 197, 263, 349]:
    Bp = BrandtModule(pp).hecke_matrix(2)
    Hp = Bp.nrows()
    cpp = Bp.charpoly('T')
    quop, remp = cpp.quo_rem(T - 3)
    Mp = ModularSymbols(pp, 2, sign=1).cuspidal_subspace()
    ok = bool(remp == 0 and quop == Mp.hecke_matrix(2).charpoly('T'))
    Ip = identity_matrix(ZZ, Hp)
    penp = (Ip - u * Bp + 2 * u**2 * Ip).det()
    rhsp = (1 - u) * (1 - 2 * u) * (u**quop.degree()) * quop((1 + 2 * u**2) / u)
    P("   p = %3d  H = %2d  dim S_2 = %2d  charpoly match %-5s  pencil deg %2d  factorises %s"
      % (pp, Hp, quop.degree(), ok, penp.degree(), bool(R(penp) == R(rhsp))))
    rec["levels"][str(pp)] = {"H": int(Hp), "dim_S2": int(quop.degree()),
                              "charpoly_match": ok,
                              "pencil_factorises": bool(R(penp) == R(rhsp))}

# --------------------------------------------------------------------- (6)
P()
P("(6) WHAT IS PRESENT AT EACH PLACE, AND WHAT IS NOT")
P("   present at q: the inverse local factor of prod_f L(f,s) and of zeta(s)zeta(s-1) at s with u=q^-s.")
P("   the six q above give six of the infinitely many finite places; B_q(167) exists at every q != 167.")
P("   absent: q = 167 itself (the ramified place, B_167 is Atkin-Lehner, not a pencil),")
P("           the archimedean factor Gamma_C(s) = 2(2pi)^-s Gamma(s),")
P("           and the analytic continuation / functional equation of the assembled product.")
Bal = BrandtModule(p).hecke_matrix(167)
P("   B_167(167) is an involution: B^2 = I : %s   eigenvalues %s"
  % (bool(Bal * Bal == identity_matrix(ZZ, Bal.nrows())), sorted(set(Bal.eigenvalues()))))
rec["ramified_place_is_involution"] = bool(Bal * Bal == identity_matrix(ZZ, Bal.nrows()))

with open(os.path.join(OUT, "143_local_euler_factors_at_every_place.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "143_local_euler_factors_at_every_place.json"), "w") as fh:
    json.dump(rec, fh, indent=2)
P()
P("written: _out/143_local_euler_factors_at_every_place.{txt,json}")
