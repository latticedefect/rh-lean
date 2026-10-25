# 29_hadron_backbones_and_mixing_fractions.sage  (2026-09-03)
# Re-verifies the backbone integers of Ch7 §7.2, §7.6, §7.7 and Ch9 §9.2 on B_2(167) (receipts
# 07_mass_spectrum/sage/02_hadron_backbones.sage, 05_strange_sector.sage; Lean MassBackbones.lean, PMNSAngle.lean):
# walk counts sigma_k = tr B^k, Q_b'(1), tr(B_3^2); the hadron/boson backbones as integers; the mass each backbone
# gives as (backbone x m_e) with NO digit correction, against PDG; the mixing fractions 4/13 (= det B_2(349)/det
# B_2(197)), 11/20, 2/91, 34/147, 1/sqrt72 against the quoted experimental values; the glueball multiples.
# PDG inputs printed.  The per-particle digit corrections are NOT re-run.  Numbers only.
from sage.all import *
R = RealField(60)
B = BrandtModule(167); T = B.hecke_matrix(2); T3 = B.hecke_matrix(3); n = T.nrows()
x = polygen(QQ, 'x'); cp = T.charpoly(x); Qb = [f for f, e in cp.factor() if f.degree() == 12][0]
s = {k: (T**k).trace() for k in range(1, 5)}
print("sigma_1..4 =", [s[k] for k in range(1, 5)], "; Q_b'(1) =", Qb.derivative()(1), "; tr(B_3^2) =", (T3*T3).trace(), "; det B_2(197) =", BrandtModule(197).hecke_matrix(2).det(), "; det B_2(349) =", BrandtModule(349).hecke_matrix(2).det())
me = R("0.51099895")
pdg = {"pi": R("139.57039"), "p": R("938.272088"), "n": R("939.565420"), "K": R("493.677"), "Lambda": R("1115.683"), "Sigma+": R("1189.37"), "Xi0": R("1314.86"), "Omega-": R("1672.45"), "J/psi": R("3096.900")}
backbones = {"pi": ("sigma_4 - S", s[4] - 5), "p": ("sigma_3 Q_b'(1)", s[3]*Qb.derivative()(1)), "n": ("1836 + 3", s[3]*Qb.derivative()(1) + 3),
             "K": ("2*3*7*23", 2*3*7*23), "Lambda": ("sigma_3 rank^2 + b", s[3]*64 + 7), "Sigma+": ("rank n_c 97", 8*3*97),
             "Xi0": ("31*83", 31*83), "Omega-": ("3*1091", 3*1091), "J/psi": ("Z_A S (120 - m_6)", 12*5*(120 - 19))}
print()
print("particle | backbone formula | backbone integer | backbone x m_e (MeV) | PDG (MeV) | rel. diff of the bare backbone")
for k, (f, val) in backbones.items():
    m = R(val)*me
    print("%-7s | %-20s | %5d | %11.4f | %11.4f | %+.2e" % (k, f, val, m, pdg[k], (m - pdg[k])/pdg[k]))
mp = R(1836)*me
print()
print("Z: 97 = sigma_2 + L_8 =", s[2] + 47, "; 97 x (1836 m_e) =", 97*mp, "MeV vs PDG 91187.6 ; rel. diff %+.2e" % ((97*mp - R(91187.6))/R(91187.6)))
print("H: 133 = N_B6 - beta_0 =", 144 - 11, "; 133 x (1836 m_e) =", 133*mp, "MeV vs PDG 125250 ; rel. diff %+.2e" % ((133*mp - R(125250))/R(125250)))
print()
print("mixing: sin^2 theta_12 = 4/13 =", R(4/QQ(13)), "(= det ratio 48/156 =", QQ(48)/156, ") vs 0.307(13) ; theta_12 =", R(asin(sqrt(4/QQ(13)))*180/pi), "deg vs 33.44 +- 0.77")
print("        sin^2 theta_23 = 11/20 =", R(11/QQ(20)), "; theta_23 =", R(asin(sqrt(11/QQ(20)))*180/pi), "deg vs 49.2 +- 1.0")
print("        sin^2 theta_13 = 2/91 =", R(2/QQ(91)), "; theta_13 =", R(asin(sqrt(2/QQ(91)))*180/pi), "deg vs 8.54 +- 0.12")
print("        sin^2 theta_W (tree) = 34/147 =", R(34/QQ(147)), "vs 0.23122(3) ; alpha_s = 1/sqrt(tr B_3^2) =", R(1/sqrt((T3*T3).trace())), "vs 0.1180(9) ; g_A = 65/51 =", R(65/QQ(51)), "vs 1.2754(13)")
print("quarks (bare backbones x m_e, MeV): u 50/13 ->", R(50/QQ(13))*me, "(PDG 2.16) ; d 9 ->", 9*me, "(4.67) ; s 184 ->", 184*me, "(93.5) ; c 2495 ->", 2495*me, "(1275) ; b 8180 ->", 8180*me, "(4180) ; t 337711 ->", 337711*me, "(172570)")
LQCD = R(213.0)   # MeV, the source's Lambda_QCD convention is not re-derived here; scale chosen to reproduce N = 8 -> 1704 MeV
print("glueballs N x 213 MeV: N = 7, 8, 11, 12 ->", [R(N)*LQCD for N in (7, 8, 11, 12)], "vs 1505(30), 1710(50), 2390(120), 2560(120) (the 213 MeV scale is inferred from the source's 8 -> 1704)")

# ---- the measured ratios m/m_e (PDG central values) beside the backbone integers ----
print()
print("particle | m/m_e measured | nearest integer | backbone | equal")
ratios = {"pi": R("139.57039"), "p": R("938.272088"), "n": R("939.565420"), "K": R("493.677"), "Lambda": R("1115.683"),
          "Sigma+": R("1189.37"), "Xi0": R("1314.86"), "Omega-": R("1672.45"), "J/psi": R("3096.900"),
          "c": R("1275"), "b": R("4180"), "t": R("172570")}
bb = dict((k, v[1]) for k, v in backbones.items()); bb.update({"c": 2495, "b": 8180, "t": 337711})
for k, m in ratios.items():
    r = m/me
    print("%-7s | %12.3f | %7d | %7d | %s" % (k, r, round(r), bb[k], round(r) == bb[k]))
print("m_Z/m_p =", R(91187.6)/R(938.272088), "-> 97 ; m_H/m_p =", R(125250)/R(938.272088), "-> 133 (rounded down)")
