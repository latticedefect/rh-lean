"""
Exact quaternion-base-change and inert-prime Hecke calculation, 2026-09-06.
"""

from sage.all import *

checks = {}

def check(name, condition):
    checks[name] = bool(condition)
    assert checks[name], "FAILED: " + name

F = QuadraticField(5, 'r5')
r5 = F.gen()

B_Q = QuaternionAlgebra(QQ, -1, -167)
B_F = QuaternionAlgebra(F, -1, -167)
H_F = QuaternionAlgebra(F, -1, -1)

print("B_Q finite ramification:", B_Q.ramified_primes())
print("B_Q definite:", B_Q.is_definite())
print("167 factorization in Q(sqrt(5)):", F(167).factor())
print("2 factorization in Q(sqrt(5)):", F(2).factor())
print("B_Q base change ramification (finite, real):", B_F.ramified_places())
print("Hamilton algebra ramification (finite, real):", H_F.ramified_places())
print("base change isomorphic to Hamilton/icosian algebra:", B_F.is_isomorphic(H_F))
check("rational algebra ramified exactly at 167", B_Q.ramified_primes() == [167])
check("rational algebra definite", B_Q.is_definite())
bf_finite, bf_real = B_F.ramified_places()
hf_finite, hf_real = H_F.ramified_places()
check("base change has no finite ramification", bf_finite == [])
check("base change ramified at both real places", len(bf_real) == 2)
check("Hamilton algebra has no finite ramification", hf_finite == [])
check("Hamilton algebra ramified at both real places", len(hf_real) == 2)
check("base change is Hamilton algebra", B_F.is_isomorphic(H_F))

P2 = F.ideal(2)
print("Norm((2)):", P2.norm())
print("rational T_2 valency:", 2 + 1)
print("Q(sqrt(5)) T_(2) valency:", P2.norm() + 1)
P167 = F.ideal(167)
check("2 inert", P2.is_prime() and P2.norm() == 4)
check("167 inert", P167.is_prime() and P167.norm() == 167^2)
check("rational valency 3", 2 + 1 == 3)
check("inert quadratic valency 5", P2.norm() + 1 == 5)

R = PolynomialRing(QQ, 'a')
a = R.gen()
gold = a^2 + a - 1
A2_basechange = (a^2 - 4).mod(gold)
print("golden polynomial for a_2:", gold)
print("inert base-change coefficient A_(2)=a_2^2-4 mod gold:", A2_basechange)

S = PolynomialRing(QQ, 'y')
y = S.gen()
base_poly = ((-3-y)^2 + (-3-y) - 1).monic()
print("minimal polynomial of A_(2):", base_poly)

T = PolynomialRing(QQ, 'c')
c = T.gen()
normalized_poly = ((2*c)^2 + 5*(2*c) + 5) / 4
print("minimal polynomial of normalized c_(2)=A_(2)/sqrt(N(2)):", normalized_poly)
print("phase relation: if a_2/sqrt(2)=2*cos(theta), then A_(2)/2=2*cos(2*theta)")
check("golden polynomial irreducible", gold.is_irreducible())
check("base coefficient reduces to -a-3", A2_basechange == -a-3)
check("base coefficient polynomial", base_poly == y^2+5*y+5 and base_poly.is_irreducible())
check("normalized coefficient polynomial", normalized_poly == c^2+QQ(5)/2*c+QQ(5)/4)

# Integral orders: scalar extension of the level-167 maximal order versus an icosian basis.
iF, jF, kF = B_F.gens()
brandt_basis_F = [(1+jF)/2, (iF+kF)/2, jF, kF]
brandt_trace_gram = matrix(F, 4, 4,
    lambda u, v: (brandt_basis_F[u] * brandt_basis_F[v]).reduced_trace())
print("scalar-extended Brandt trace-Gram determinant:", brandt_trace_gram.det())
print("scalar-extended Brandt determinant ideal:", F.ideal(brandt_trace_gram.det()).factor())

OF = F.ring_of_integers()

def basis_coordinate_matrix(basis):
    return matrix(F, [vector(F, q.coefficient_tuple()) for q in basis]).transpose()

def coordinates_in_basis(q, basis, coordinate_matrix):
    return coordinate_matrix.solve_right(vector(F, q.coefficient_tuple()))

def verify_order_basis(label, basis):
    coordinate_matrix = basis_coordinate_matrix(basis)
    check(label + " basis independent", coordinate_matrix.det() != 0)
    for u in range(4):
        check(label + " trace integral %s" % u, basis[u].reduced_trace() in OF)
        check(label + " norm integral %s" % u, basis[u].reduced_norm() in OF)
        for v in range(4):
            coeffs = coordinates_in_basis(basis[u] * basis[v], basis, coordinate_matrix)
            check(label + " closure %s,%s" % (u, v), all(z in OF for z in coeffs))

rational_max_order = B_Q.maximal_order()
check("rational maximal order discriminant 167", rational_max_order.discriminant() == 167)
extended_rational_basis = [B_F(list(x.coefficient_tuple())) for x in rational_max_order.basis()]
check("displayed Brandt basis is rational maximal-order basis",
      set(brandt_basis_F) == set(extended_rational_basis))
verify_order_basis("scalar Brandt order", brandt_basis_F)
check("scalar Brandt Gram determinant -167^2", brandt_trace_gram.det() == -167^2)
check("scalar Brandt determinant ideal (167)^2",
      F.ideal(brandt_trace_gram.det()) == P167^2)

iH, jH, kH = H_F.gens()
phi = (1+r5)/2
icosian_basis = [H_F(1), iH, (1+iH+jH+kH)/2,
                 (-1+(phi-1)*iH-phi*jH)/2]
icosian_trace_gram = matrix(F, 4, 4,
    lambda u, v: (icosian_basis[u] * icosian_basis[v]).reduced_trace())
print("icosian trace-Gram determinant:", icosian_trace_gram.det())
print("icosian determinant ideal:", F.ideal(icosian_trace_gram.det()).factor())
print("icosian determinant is a unit:", F.ideal(icosian_trace_gram.det()) == F.ideal(1))
print("reduced discriminant ideals: scalar Brandt=(167), icosian=(1)")
print("discriminant index ideal forced under containment:", F.ideal(167))
print("absolute norm of that index ideal:", F.ideal(167).norm())
verify_order_basis("icosian order", icosian_basis)
check("icosian Gram determinant -phi^2", icosian_trace_gram.det() == -phi^2)
check("icosian determinant ideal unit", F.ideal(icosian_trace_gram.det()) == F.ideal(1))
check("forced index ideal norm", P167.norm() == 27889)

# The inert Satake square has the same quartic field, with an explicit inverse.
P2 = PolynomialRing(QQ, names=('X', 'aa'))
X, aa = P2.gens()
alpha_resultant = (aa^2+aa-1).resultant(X^2-aa*X+2, aa)
beta_resultant = (aa^2+5*aa+5).resultant(X^2-aa*X+4, aa)
print("minimal polynomial candidate for alpha:", alpha_resultant.factor())
print("minimal polynomial candidate for beta=alpha^2:", beta_resultant.factor())
print("inverse formulas: a=-3-beta-4/beta; alpha=(beta+2)/a")
Rz = PolynomialRing(QQ, 'z')
z = Rz.gen()
alpha_poly = z^4 + z^3 + 3*z^2 + 2*z + 4
beta_poly = z^4 + 5*z^3 + 13*z^2 + 20*z + 16
check("alpha polynomial irreducible", alpha_poly.is_irreducible())
check("beta polynomial irreducible", beta_poly.is_irreducible())
alpha_resultant_z = Rz(alpha_resultant.univariate_polynomial().list())
beta_resultant_z = Rz(beta_resultant.univariate_polynomial().list())
check("alpha resultant exact", alpha_resultant_z == alpha_poly)
check("beta resultant exact", beta_resultant_z == beta_poly)

Kalpha = NumberField(alpha_poly, 'alpha')
alpha = Kalpha.gen()
beta = alpha^2
a_in_Kalpha = alpha + 2/alpha
check("a reconstructed from alpha is golden", a_in_Kalpha^2 + a_in_Kalpha - 1 == 0)
check("beta has asserted minimal polynomial", Rz(beta.minpoly().list()) == beta_poly)
check("a reconstructed from beta", a_in_Kalpha == -3-beta-4/beta)
check("alpha explicitly reconstructed from beta", alpha == (beta+2)/a_in_Kalpha)
check("beta generates the same quartic field", beta.minpoly().degree() == Kalpha.degree())

print("CHECKS PASSED:", sum(checks.values()), "/", len(checks))
print("ALL EXACT ASSERTIONS PASSED")
