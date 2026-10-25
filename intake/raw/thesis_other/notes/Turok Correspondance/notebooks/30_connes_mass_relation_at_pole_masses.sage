# 30_connes_mass_relation_at_pole_masses.sage  (2026-09-03)
# Re-verifies Ch7 §7.8.3b (receipt experiments/sage/ch07_spectrum/connes_mass_relation_test.sage): the
# Chamseddine-Connes-Marcolli sum rule sum_gen (m_nu^2 + m_e^2 + 3 m_u^2 + 3 m_d^2) = 8 M_W^2 evaluated at PDG pole
# masses (neutrino masses negligible): the ratio LHS/(8 M_W^2) against sqrt(3); the top-quark share; the ratio
# m_t(pole)/m_t(Lambda) quoted by the source (172.57/131.17) against 3^(1/4).  PDG inputs printed.  Numbers only.
from sage.all import *
R = RealField(50)
lep = [R("0.00051099895"), R("0.1056583755"), R("1.77686")]           # GeV
up = [R("0.00216"), R("1.275"), R("172.57")]; down = [R("0.00467"), R("0.0935"), R("4.18")]   # GeV, PDG pole/MSbar as the source uses
MW = R("80.369")
print("PDG inputs (GeV): leptons", lep, "; up-type", up, "; down-type", down, "; M_W =", MW)
lhs = sum(m**2 for m in lep) + 3*sum(m**2 for m in up) + 3*sum(m**2 for m in down)
ratio = lhs/(8*MW**2)
print("sum_gen(m_e^2 + 3 m_u^2 + 3 m_d^2) / (8 M_W^2) =", ratio, "; sqrt(3) =", R(sqrt(3)), "; rel. diff %+.2e" % ((ratio - R(sqrt(3)))/R(sqrt(3))))
print("top-quark share of the LHS:", 3*up[2]**2/lhs)
r = R("172.57")/R("131.17")
print("m_t(pole)/m_t(Lambda) quoted =", r, "; 3^(1/4) =", R(3)**(R(1)/4), "; rel. diff %+.2e" % ((r - R(3)**(R(1)/4))/R(3)**(R(1)/4)))
