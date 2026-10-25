# 35_bounce_krein_floor_and_curvature_cap.sage  (2026-09-04)
# The bounce content of Ch12 §12.1.6 on the operator, at 167 and at the three particle levels.  Stands on
# 11_qm_brandt_arithmetic/sage/46_cosmological_bounce_krein.sage (receipt; Krein split by eigenvalue sign, the
# never-condense floor 1/(1+q|lambda|) < 1, the photon pole q = 1/3, the Deligne curvature cap 3 - lambda_min <= 3 + 2 sqrt 2,
# the toy Friedmann H^2 ~ rho_m a^-3 - rho_S a^-6) and 12_cosmology_gravity receipts krein_cross_level (the (n+, n-) at
# 197, 263, 349).  Adds: the Galois involution sqrt5 -> -sqrt5 on the golden pair swaps the sectors.  Numbers only.
from sage.all import *
K5 = QuadraticField(5, 'r5'); r5 = K5.gen(); phi = (1 + r5)/2
print("=== (a) eigenvalue-sign split (n+, n-), the floor, the photon pole, the curvature cap, at four levels ===")
print("%5s %4s %6s %13s %10s %11s %8s" % ("p", "dim", "(n+,n-)", "lambda_min", "3-l_min", "cap 3+2r2", "photon q"))
for p in [167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2); ev = sorted([float(e) for e in matrix(RDF, B).eigenvalues()], reverse=True)
    npos = sum(1 for e in ev if e > 1e-9); nneg = sum(1 for e in ev if e < -1e-9); nzero = len(ev) - npos - nneg
    print("%5d %4d %6s %13.4f %10.4f %11.4f %8.4f %s" % (p, len(ev), "(%d,%d)" % (npos, nneg), ev[-1], 3 - ev[-1], 3 + 2*sqrt(2.0), 1/ev[0], "(+%d zero)" % nzero if nzero else ""))
B = BrandtModule(167).hecke_matrix(2); ev = sorted([float(e) for e in matrix(RDF, B).eigenvalues()], reverse=True)
neg = [e for e in ev if e < -1e-9]
print("the seven negative eigenvalues at 167 and 1/(1+q|lambda|) at q = 1/3:", [(round(l,4), round(1/(1 - l/3),4)) for l in neg])
print("all below 1:", all(1/(1 - l/3) < 1 for l in neg), "; and for every q > 0 since 1/(1+q|l|) < 1 identically")
print()
print("=== (b) the golden pair under the Galois involution sqrt5 -> -sqrt5 ===")
a1 = 1/phi; a2 = -phi
sig = K5.hom([-r5])
print("orbit-a roots of T^2 + T - 1:", a1, "=", float(a1), "and", a2, "=", float(a2))
print("sigma(1/phi) =", sig(a1), "=", float(sig(a1)), "; sigma(-phi) =", sig(a2), "=", float(sig(a2)))
print("signs: 1/phi > 0 (condensing sector), -phi < 0 (floor); the involution exchanges them:", sig(a1) == a2 and sig(a2) == a1)
print()
print("=== (c) the toy Friedmann bounce H^2 ~ rho_m a^-3 - rho_S a^-6, a_min = (rho_S/rho_m)^(1/3) ===")
rho_m = 1.0; rho_S = 0.01; amin = (rho_S/rho_m)**(1/3)
print("rho_S/rho_m = 0.01 : a_min = %.4f" % amin)
for f in [0.5, 0.9, 1.0, 1.5, 3.0, 10.0]:
    a = f*amin; H2 = rho_m*a**-3 - rho_S*a**-6
    print("  a/a_min = %4.1f : H^2 ~ %12.4f : %s" % (f, H2, "forbidden" if H2 < -1e-9 else ("bounce" if abs(H2) < 1e-9 else "expansion")))
print("rho_S from the Brandt data: not computed here (open in the source)")
print("END 35")
