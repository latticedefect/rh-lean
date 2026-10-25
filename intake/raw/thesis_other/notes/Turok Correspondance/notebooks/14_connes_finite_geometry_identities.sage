# 14_connes_finite_geometry_identities.sage  (2026-09-03)
# Re-verifies the computable rows of the Connes-F table of Ch15 §15.10.10c (thesis receipt
# 15_self_energy_synthesis/sage/70_yukawa_bridge.sage) on B_2(167): Q_b'(1) = sigma_1 + sigma_2; Q_a'(1);
# 3 Q_b'(1) + Q_a'(1); the orbit-a quartic moment phi^4 + phi^{-4}; dim(C + H + M_3(C)) = 1 + 4 + 9;
# 240/15; the orbit-b degree; the number of shed vertices in the Ricci-flow surgery is NOT recomputed here
# (notebook 18).  The mass relation at pole masses (PDG input) is omitted.  Numbers only.
from sage.all import *
x = polygen(QQ, 'x')
T = BrandtModule(167).hecke_matrix(2); n = T.nrows()
cp = T.charpoly(x); fac = dict(cp.factor())
Qa = x**2 + x - 1; Qb = [f for f in fac if f.degree() == 12][0]
s1 = T.trace(); s2 = (T*T).trace()
print("Q_a'(1) =", Qa.derivative()(1), " ; Q_b'(1) =", Qb.derivative()(1), " ; sigma_1 + sigma_2 =", s1 + s2, " ; equal:", Qb.derivative()(1) == s1 + s2)
print("3 Q_b'(1) + Q_a'(1) =", 3*Qb.derivative()(1) + Qa.derivative()(1), " ; n_c S beta_0 = 3*5*11 =", 3*5*11)
K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1 + r5)/2
print("orbit-a quartic moment phi^4 + phi^-4 =", phi**4 + phi**-4, " ; sigma_4 of the two orbit-a eigenvalues =", (1/phi)**4 + (-phi)**4)
print("dim(C (+) H (+) M_3(C)) = 1 + 4 + 9 =", 1 + 4 + 9, " ; genus X_0(167) =", Gamma0(167).genus())
print("240 / 15 =", 240/15, " ; orbit-b degree =", Qb.degree(), " = n_c sigma_1 =", 3*4)
print("cuspidal dimension 14 = 2 + 12:", n - 1 == Qa.degree() + Qb.degree())
