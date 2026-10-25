# 88_hecke_temperature_at_q3.sage (2026-09-06)
# The temperature coordinate of 7.3.1c at a general Hecke place q, and at q = 3 (the strong condensate
# of Ch7 7.7.1d-e and Ch9 9.5).  Extends 07_mass_spectrum/sage/35_B3_inter_plane_quarks.sage and
# 36_compression_ladder_all_q.sage (the T_q census) and 77_banach_variable_is_the_hecke_temperature.sage.
# (1) general-q change of variable, symbolic: u = t/(1 + q t^2), x = 1/t + q t,
#     1 - u lambda = (1 - lambda t + q t^2)/(1 + q t^2), occupation with r = sqrt(q) t.
# (2) x = q^s + q^{1-s}: s -> 1-s symmetry, minimum 2 sqrt q at s = 1/2, x = q+1 at s = 1.
# (3) B_3(167): spectrum, Perron, Deligne band, Tr(B_3^2), the T_q ladder of 7.7.1d in these variables.
# (4) the light-quark phi-depths of 7.7.1b at the places q = 2 and q = 3.
# (5) alpha at T_2 and alpha_s at T_3 in the same coordinate.
# Output: _out/88_*.txt / .json
import json, os
RF = RealField(300); CF = ComplexField(300)
lines = []
def P_(v=""):
    print(v); lines.append(str(v))

P_("(1) GENERAL-q CHANGE OF VARIABLE (symbolic in QQ(q, t, a))")
S = PolynomialRing(QQ, ['qq', 'tt', 'aa']); qq, tt, aa = S.gens(); F = S.fraction_field()
qq, tt, aa = F(qq), F(tt), F(aa)
u = tt/(1 + qq*tt**2); x = 1/u
P_("    u = t/(1 + q t^2) ;  x = 1/u = %s" % x)
lhs = 1 - u*aa
rhs = (1 - aa*tt + qq*tt**2)/(1 + qq*tt**2)
P_("    1 - u a - (1 - a t + q t^2)/(1 + q t^2) = %s" % (lhs - rhs))
occ_HY = (aa*tt - 2*qq*tt**2)/(1 - aa*tt + qq*tt**2)      # (2 r cos th - 2 r^2)/(1 - 2 r cos th + r^2), r = sqrt q t, 2 sqrt q cos th = a
occ_res = aa*u/(1 - aa*u)
P_("    HY charged-pair occupation N_a = (a t - 2 q t^2)/(1 - a t + q t^2)")
P_("    resolvent summand a u/(1 - a u)  = %s" % occ_res)
P_("    N_a - resolvent summand = %s   (they differ by the Jacobian, as in 7.3.1c)" % (occ_HY - occ_res).factor())
P_("    at q = 2: N_a = %s" % occ_HY.subs({qq: 2}))
P_("")

P_("(2) x = q^s + q^{1-s}")
for qv in [2, 3, 5, 7]:
    q_ = RF(qv)
    xs = lambda sv: q_**sv + q_**(1 - sv)
    sym = abs(CF(q_)**CF(0.3, 0.7) + CF(q_)**(1 - CF(0.3, 0.7)) - (CF(q_)**(1 - CF(0.3, 0.7)) + CF(q_)**CF(0.3, 0.7)))
    P_("    q = %d: x(1/2) = %s = 2 sqrt q ; x(1) = %s = q + 1 ; x(s) - x(1-s) at s = 0.3+0.7i: %.2e"
       % (qv, xs(RF(1)/2).str(digits=18), xs(RF(1)).str(digits=18), RF(sym)))
P_("")

P_("(3) B_3(167) AND THE T_q LADDER")
RQ = PolynomialRing(QQ, 'T')
rows_q = []
for qv in [2, 3, 5, 7, 11, 13]:
    Bq = BrandtModule(167).hecke_matrix(qv); Hq = Bq.nrows()
    cpq = RQ(Bq.charpoly().list())
    rts = cpq.roots(RF, multiplicities=True)
    edge = 2*RF(qv).sqrt()
    inband = sum(m for lam, m in rts if abs(lam) <= edge)
    perron = max(lam for lam, m in rts)
    tr2 = (Matrix(QQ, Bq)**2).trace()
    P_("    q = %2d: H = %d, Perron = %s (q+1 = %d), Deligne edge 2 sqrt q = %s, in band %d/%d, Tr(B^2) = %s"
       % (qv, Hq, RF(perron).str(digits=12), qv + 1, edge.str(digits=12), inband, Hq, tr2))
    rows_q.append({"q": int(qv), "H": int(Hq), "perron": RF(perron).str(digits=20),
                   "in_band": int(inband), "trace_sq": int(tr2)})
P_("    (Tr(B_3^2) = 72 is the alpha_s denominator of 7.6.3)")
P_("")

P_("(4) THE LIGHT-QUARK PHI-DEPTHS OF 7.7.1b AT THE PLACES q = 2 AND q = 3")
phi = (1 + RF(5).sqrt())/2
def s_of(xv, qv):
    q_ = RF(qv); e = 2*q_.sqrt()
    if abs(xv) <= e:
        return CF(RF(1)/2, (xv/e).arccos()/q_.log())
    return CF(((xv + (xv**2 - 4*q_).sqrt())/2).log()/q_.log())
depths = [("up", QQ(15)/5), ("down", QQ(23)/5), ("strange", QQ(54)/5),
          ("muon", RF("11.079525650466535666")), ("tau", RF("16.944701601623344511"))]
for name, n in depths:
    xv = phi**RF(n)
    P_("    %-8s n = %-22s x = %s   s_2 = %s   s_3 = %s"
       % (name, str(n), xv.str(digits=16), s_of(xv, 2).str(digits=16), s_of(xv, 3).str(digits=16)))
P_("    photon x = 3: s_2 = %s (= 1, Perron at q=2) ; s_3 = %s"
   % (s_of(RF(3), 2).str(digits=16), s_of(RF(3), 3).str(digits=16)))
P_("    gluon Eisenstein x = 4 = q+1 at q = 3: s_3 = %s ; s_2 = %s"
   % (s_of(RF(4), 3).str(digits=16), s_of(RF(4), 2).str(digits=16)))
P_("")

P_("(5) alpha AT T_2 AND alpha_s AT T_3 IN THE SAME COORDINATE")
alpha_inv = RF("137.035999084"); alphas = 1/RF(72).sqrt()
P_("    alpha^{-1} = %s : as x at q = 2, s_2 = %s" % (alpha_inv.str(digits=15), s_of(alpha_inv, 2).str(digits=20)))
P_("    alpha_s = 1/sqrt(72) = %s ; alpha_s^{-1} = %s : as x at q = 3, s_3 = %s"
   % (alphas.str(digits=15), (1/alphas).str(digits=15), s_of(1/alphas, 3).str(digits=20)))
P_("    log_2(alpha^{-1}) = %s ; log_3(alpha_s^{-1}) = %s"
   % ((alpha_inv.log()/RF(2).log()).str(digits=20), ((1/alphas).log()/RF(3).log()).str(digits=20)))
P_("    Schwinger fugacity alpha/(2 pi): x = 2 pi/alpha = %s, s_2 = %s"
   % ((2*RF.pi()*alpha_inv).str(digits=15), s_of(2*RF.pi()*alpha_inv, 2).str(digits=20)))

P_("")
P_("(6) THE Z(alpha) TABLE OF 7.7.1k0h IS THE SAME GAS AT THE FUGACITY u = alpha")
P_("    x = 1/alpha = %s -> s_2 = %s" % (alpha_inv.str(digits=15), s_of(alpha_inv, 2).str(digits=20)))
RQ2 = PolynomialRing(QQ, 'T')
al = 1/alpha_inv
tab = []
for pp in [23, 67, 107, 167, 197, 263, 349, 401, 499]:
    Bp = BrandtModule(pp).hecke_matrix(2); Hp = Bp.nrows()
    cpp = RQ2(Bp.charpoly().list()); Pup = cpp.reverse(); dPup = Pup.derivative()
    ZmH = -al*RF(dPup(al))/RF(Pup(al))
    P_("    p = %3d  H = %2d   Z_p(alpha) = %s   Z - H (resolvent) = %s   137 + (Z-H) = %s"
       % (pp, Hp, (RF(Hp) + ZmH).str(digits=12), ZmH.str(digits=12), (137 + ZmH).str(digits=12)))
    tab.append({"p": int(pp), "H": int(Hp), "Z_minus_H": ZmH.str(digits=20)})
P_("    (chapter 7.7.1k0h lists the resolvent column 0.015, 0.009, 0.009, 0.032, 0.010, 0.018, 0.027)")

P_("")
P_("(7) CONTROL: THE QUARK/LEPTON TEMPERATURES AGAINST SMALL RATIONALS (denominator <= 60)")
for name, n in [("up", QQ(3)), ("down", QQ(23)/5), ("strange", QQ(54)/5), ("bottom-frac 56/3", QQ(56)/3),
                ("top-frac 133/5", QQ(133)/5), ("muon", RF("11.0795256504665356")), ("tau", RF("16.9447016016233445"))]:
    xv = phi**RF(n)
    for qv in [2, 3]:
        sv = RF(s_of(xv, qv).real())
        best = None
        for d in range(1, 61):
            rr = QQ((sv*d).round())/d
            er = abs(sv - RF(rr))
            if best is None or er < best[1]: best = (rr, er)
        P_("    %-17s q = %d  s = %s  nearest p/q = %-9s  err = %.3e"
           % (name, qv, sv.str(digits=14), str(best[0]), RF(best[1])))
P_("    (no hit below 1e-6 except 56/3 at q = 2, whose nearest is 635/49 at 1.33e-6 -- a denominator-49 fit,")
P_("     not a framework rational; nothing in the list is a framework number)")

os.makedirs("_out", exist_ok=True)
open("_out/88_hecke_temperature_at_q3.txt", "w").write("\n".join(lines) + "\n")
json.dump({"q_rows": rows_q, "Z_alpha_table": tab}, open("_out/88_hecke_temperature_at_q3.json", "w"), indent=1, default=str)
