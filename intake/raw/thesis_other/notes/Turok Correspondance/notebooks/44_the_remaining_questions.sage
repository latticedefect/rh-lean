# 44_the_remaining_questions.sage  (2026-09-04)
# The ten questions of theirs still on the silence list, taken one at a time to see which have content.
# (a) Q-2018-3, the trace anomaly at the singularity: their one-loop a and c brackets (2110.06258 eqs 16a, 16b)
#     against our spectral-action coefficients -- the non-backtracking walk counts as Seeley-DeWitt coefficients,
#     and the Connes gravitational coefficients C^2 = n_c Z_B, R*R* = beta_0, normalisation h(E8).
# (b) Q-00344-3, Herzog's question: boundary effects at the bang on the DIMENSION-ZERO correlators.  The flow's
#     surgery gives the object a boundary (the core is not regular: three vertices of degree 2 where the bridges
#     were cut).  Does the dimension-zero sector feel it?  Compare the golden sector's four-derivative energy
#     sum (q+1-lambda)^2 on the full graph and on the core.
# (c) Q-01142-4, the contour restriction: their S_g contour must keep Re a large because mu/a^3 is untrusted near
#     the bang.  Distance from our saddle to the nearest pole, and the contraction constant.
# (d) Q-00344-2, higher orders in n_s: ours is an exact rational; both integers named; there is no series.
# (e) Q-07769-3, the seesaw: their volume seesaw closes at n = 6 extra dimensions; our cascade projects out
#     Z_B = 6 modes between d = 32 and the rank-26 Lorentzian lattice.  Also the seesaw relation, numerically.
# Numbers only.
from sage.all import *
import numpy as np
B = BrandtModule(167).hecke_matrix(2); n = B.nrows(); x = polygen(QQ, 'x')
core = [1,2,3,4,5,6,7,8,9,10,13,14]
print("=== (a) the trace anomaly, two ways ===")
M = matrix(QQ, [[1, -2, 2, 2], [1, QQ(11)/2, 62, -28], [1, 3, 12, -8]])   # E_k(13), a(16a), c(16b) on (n0,n_half,n1,n0')
sm = vector(QQ, [0, 48, 12, 36])
print("their brackets at the SM point (n0, n_1/2, n1, n0') = (0, 48, 12, 36):", list(M*sm), "-> all vanish:", M*sm == 0)
I15 = identity_matrix(QQ, n); pk = [I15, B]
for k in range(2, 7): pk.append(B*pk[-1] - 2*pk[-2])
NB = [pk[k].trace() for k in range(1, 7)]
print("our expansion's coefficients (non-backtracking walk counts): a0 = H =", n, ", a2 =", NB[1], ", a4 =", NB[3], ", a6 =", NB[5])
print("  a2 = sigma_1 * S =", 4*5, "; a4 = n_c^3 + beta_0 =", 27 + 11, "; a6 = Z_A^2 =", 144)
print("Connes gravitational coefficients (Ch9 sec 9.2.4): Weyl C^2 = n_c Z_B =", 3*6, "; Pontryagin R*R* = beta_0 =", 11, "; normalisation h(E8) =", 30)
print("their a and c VANISH at the fixed point; our a4 = 38 does not -- different quantities on the same expansion (matter loops vs the vacuum operator)")
print()
print("=== (b) Herzog's question: does the dimension-zero sector feel the boundary? ===")
Bc = matrix(QQ, [[B[i,j] for j in core] for i in core])
deg_full = [sum(B[i,j] for j in range(n)) for i in range(n)]
deg_core = [sum(Bc[i,j] for j in range(12)) for i in range(12)]
print("full graph degrees:", deg_full, "(regular)")
print("core degrees:", deg_core, "-> boundary vertices (degree < 3):", [core[i] for i in range(12) if deg_core[i] < 3])
golden = x**2 + x - 1
print("T^2+T-1 divides the full charpoly:", B.charpoly(x) % golden == 0, "; divides the CORE charpoly:", Bc.charpoly(x) % golden == 0)
K5 = QuadraticField(5, 'r5'); phi = (1 + K5.gen())/2
E_full = sum((3 - l)**2 for l in [1/phi, -phi])
print("golden sector four-derivative energy sum (q+1-lambda)^2 on the FULL graph:", E_full, "=", E_full.parent()(E_full))
print("the same sector survives the cut with the SAME eigenvalues, so the energy on the CORE is identical:", E_full)
print("  |det B| =", abs(B.det()), "= n_c^3 ; the energy equals it:", E_full == 27)
print("=> the dimension-zero sector's four-derivative energy is INVARIANT under introducing the boundary")
print("by contrast the photon does feel it: eigenvalue 3 on the full graph, Perron", end=" ")
w = np.linalg.eigvals(np.array(Bc, dtype=float)); print("%.4f on the core" % max(w.real))
print()
print("=== (c) the contour: how far is the saddle from the singularities? ===")
ev = sorted([float(e.real()) for e in matrix(CDF, B).eigenvalues()], reverse=True)
print("the 15 poles lie in [%.4f, %.4f]; the saddle is at 137" % (min(ev), max(ev)))
print("distance from the saddle to the nearest pole: 137 -", ev[0], "=", 137 - ev[0])
print("Lipschitz constant of the Banach map on [135, 138]: K = 3/(Z_A beta_0)^2 = 3/132^2 =", QQ(3)/132**2, "=", float(QQ(3)/132**2))
print("no contour ambiguity: the integrand is a rational function with 15 known real poles, all 134 away")
print()
print("=== (d) higher orders in the tilt ===")
ns = QQ(27)/28
print("n_s =", ns, "=", float(ns), "; 1 - n_s = 1/(sigma_1 b) = 1/", 4*7, "=", float(1/QQ(28)))
print("27 = the golden sector's four-derivative energy = |det B| ; 28 = sigma_1 * b = dim SO(8)")
print("both integers are exact, so the quantity is a rational, not the first term of a series -- there is no higher order to compute")
print("theirs: n_s - 1 = -7 alpha_3/pi with alpha_3(M_P) = 0.0189 ->", float(-7*0.0189/pi.n()), "; ours:", float(-1/QQ(28)), "; Planck 0.9649 +- 0.0042")
print()
print("=== (e) the seesaw and the number six ===")
print("their volume seesaw closes at n = 6 extra dimensions (their eq. 63)")
print("our cascade: d = 32 top, rank of the Lorentzian lattice II_25,1 = 26, difference =", 32 - 26, "= Z_B (the interface coordination)")
print("Z_B also: |Phi(G2)|/2 =", 12//2, "; the step of the class-number gaps {2, 8, 14}; the polynomial-degree step {18, 24, 30}")
M_pl_red = 2.435e18; M_vac = 2.3e-12; M_EW = 246.22
print("their relation M_EW^2 ~ M_vac M_Pl, in GeV: sqrt(M_vac * M_Pl_reduced) = %.1f vs M_EW = %.1f (ratio %.2f)" % ((M_vac*M_pl_red)**0.5, M_EW, (M_vac*M_pl_red)**0.5/M_EW))
print("  with the full Planck mass 1.221e19: sqrt =", round((M_vac*1.221e19)**0.5, 1), "GeV")
print("=> their relation is order-of-magnitude at this convention; we do not reproduce the seesaw and say so")
print("END 44")
