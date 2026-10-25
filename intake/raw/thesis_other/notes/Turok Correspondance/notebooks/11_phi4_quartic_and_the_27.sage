# 11_phi4_quartic_and_the_27.sage  (2026-09-03)
# Re-verifies write-up §2c/§3 (thesis receipts experiments/sage/ch12_cosmology/krein_phi4_jacobi.sage,
# 12_cosmology_gravity/sage/22): the golden-sector energy sum_{orbit-a} (3 - lambda)^2 exactly in Q(sqrt5);
# the quartic F''''(beta) = 6 sum_i lambda_i/(beta - lambda_i)^4 of Gamma_eff at the receipt's beta* = 137.036
# (an INPUT here), its split into the Krein-positive and Krein-negative eigenvalue sectors and their ratio;
# the same split at several other beta to show what the sign depends on; the leading-order statement
# F'''' ~ 6 tr(B)/beta^4.  Numbers only.
from sage.all import *
K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1 + r5)/2
a, b = 1/phi, -phi
E27 = (3 - a)**2 + (3 - b)**2
print("orbit-a energy sum (3 - lambda)^2 over {1/phi, -phi} =", E27, " (exact in Q(sqrt5)); |det B_2(167)| = 27")
T = BrandtModule(167).hecke_matrix(2)
eigs = sorted(T.change_ring(RDF).eigenvalues())
pos = [e for e in eigs if e > 0]; neg = [e for e in eigs if e < 0]
print("eigenvalues: %d positive, %d negative ; tr B = %.6f ; sum pos = %.6f ; sum neg = %.6f" % (
    len(pos), len(neg), sum(eigs), sum(pos), sum(neg)))
def F4(beta, S): return 6*sum(e/(beta - e)**4 for e in S)
for beta in [137.036, 50.0, 12.0, 6.0, 4.0]:
    fp, fn = F4(beta, pos), F4(beta, neg)
    print("beta = %8.3f : F'''' = %.6e ; positive sector %.6e ; negative sector %.6e ; ratio neg/pos = %.6f ; pos/neg = %.6f ; 6 tr B / beta^4 = %.6e" % (
        beta, fp + fn, fp, fn, fn/fp, fp/fn, 6*sum(eigs)/beta**4))
print("1/phi = %.6f ; phi = %.6f" % (float(1/phi), float(phi)))
print("orbit-a contribution at beta* (1/phi and -phi terms): %.6e , %.6e" % (6*float(a)/(137.036 - float(a))**4, 6*float(b)/(137.036 - float(b))**4))
