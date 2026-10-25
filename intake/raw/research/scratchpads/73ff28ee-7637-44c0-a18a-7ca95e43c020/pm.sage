import time
q = 50021
F = GF(q^2, 'b')
rts = PolynomialRing(F, 'X')(hilbert_class_polynomial(-108)).roots()
jx = rts[0][0]
R = PolynomialRing(F, 'Y')
for ell in [5, 101, 307, 593]:
    t = time.time()
    f = pari.polmodular(ell, 0, jx.__pari__(), 'y')
    g = R([F(c) for c in f.Vecrev()])
    print(ell, g.degree(), "%.2fs" % (time.time() - t))
# sanity vs Sage at small ell
f5 = R([F(c) for c in pari.polmodular(5, 0, jx.__pari__(), 'y').Vecrev()])
from sage.schemes.elliptic_curves.mod_poly import classical_modular_polynomial
print(f5 == classical_modular_polynomial(5, jx).change_variable_name('Y'))
