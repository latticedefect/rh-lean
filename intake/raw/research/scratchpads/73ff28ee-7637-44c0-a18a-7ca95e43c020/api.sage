p = 167
F = GF(p^2, 'a')
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial
P = supersingular_j_polynomial(p)
print(P.degree())
R = PolynomialRing(F, 'X')
roots = R(P).roots()
print(len(roots), [m for _, m in roots][:5])
try:
    from sage.schemes.elliptic_curves.mod_poly import classical_modular_polynomial
    j0 = roots[3][0]
    f = classical_modular_polynomial(2, j0)
    print("mod poly ok:", f.degree(), f.parent())
except Exception as ex:
    print("modpoly err", ex)
print(hilbert_class_polynomial(-108))
print(hilbert_class_polynomial(-243).degree(), hilbert_class_polynomial(-12), hilbert_class_polynomial(-27))
