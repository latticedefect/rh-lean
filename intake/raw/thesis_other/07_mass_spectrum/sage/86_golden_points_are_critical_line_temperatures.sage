# 86_golden_points_are_critical_line_temperatures.sage (2026-09-06)
# The golden remainder of Ch7 7.3.1 as a value of the fermionic determinant det(I - uB) of 7.3.1c,
# and the electron anchor x = 1 at level 197 in the gas variables.
# Extends 07_mass_spectrum/sage/76_golden_structure_icosian_unit.sage (orbit-a factor, exact Q(sqrt5))
# and 07_mass_spectrum/sage/77_banach_variable_is_the_hecke_temperature.sage (x = 2^s + 2^{1-s}).
# (1) charpoly(B_2(p)) mod (T^2 + T - 1) at p = 167, 197, 263, 349, exact.
# (2) det(I - uB) at the two golden points u = phi (x = 1/phi) and u = -1/phi (x = -phi), exact in Q(sqrt5),
#     against the remainder r T + s.
# (3) the temperature coordinate of x = 1/phi and x = -phi (both inside the Deligne disc).
# (4) the electron anchor x = 1 at level 197: resolvent, det(I - B), Ward factor, occupation at s = 1/2 + i tau.
# Output: _out/86_*.txt / .json
import json, os
RF = RealField(300); CF = ComplexField(300)
lines = []
def P_(s=""):
    print(s); lines.append(str(s))

K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1 + r5)/2
RK = PolynomialRing(K, 'T'); T = RK.gen()
RQ = PolynomialRing(QQ, 'T'); Tq = RQ.gen()
golden = Tq**2 + Tq - 1
chapter_rem = {167: (0, 0), 197: (-93, 59), 263: (-392, -419), 349: (-59456, 36688)}
names = {167: "vacuum/photon", 197: "electron", 263: "muon", 349: "tau"}

rows = []
P_("(1)-(2)  GOLDEN REMAINDER AND THE FERMIONIC DETERMINANT AT THE GOLDEN POINTS")
P_("  det(I - uB) = u^H charpoly(1/u);  charpoly(T) = Q(T)(T^2+T-1) + rT + s")
P_("  u = phi   -> 1/u = 1/phi = phi - 1 : det = phi^H (r(phi-1) + s)")
P_("  u = -1/phi-> 1/u = -phi            : det = (-1)^H phi^{-H} (s - r phi)")
P_("")
for p in [167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2); H = B.nrows()
    cp = RQ(B.charpoly().list())
    Qq, rem = cp.quo_rem(golden)
    r_c = rem[1] if rem.degree() >= 1 else QQ(0); s_c = rem[0]
    ok_chapter = (int(r_c), int(s_c)) == chapter_rem[p]
    cpK = RK(cp)
    det_phi = phi**H * cpK(phi - 1)
    det_conj = (-1)**H * phi**(-H) * cpK(-phi)
    pred_phi = phi**H * (r_c*(phi - 1) + s_c)
    pred_conj = (-1)**H * phi**(-H) * (s_c - r_c*phi)
    P_("level %d (%s)  H = %d" % (p, names[p], H))
    P_("  remainder r T + s              = (%s) T + (%s)   matches chapter table: %s"
       % (r_c, s_c, ok_chapter))
    P_("  det(I - phi B)      exact      = %s" % det_phi)
    P_("  phi^H (r(phi-1) + s) exact     = %s   equal: %s" % (pred_phi, bool(det_phi == pred_phi)))
    P_("  det(I + B/phi)      exact      = %s" % det_conj)
    P_("  (-1)^H phi^-H (s - r phi)      = %s   equal: %s" % (pred_conj, bool(det_conj == pred_conj)))
    nphi = RF(det_phi[0]) + RF(det_phi[1])*RF(5).sqrt()
    ncnj = RF(det_conj[0]) + RF(det_conj[1])*RF(5).sqrt()
    P_("  numeric: det(I - phi B) = %s   det(I + B/phi) = %s" % (nphi.str(digits=18), ncnj.str(digits=18)))
    P_("  norm N(r + s) style: N(r(phi-1)+s) = %s ;  |remainder| = sqrt(r^2+s^2) = %s"
       % ((r_c*(phi-1) + s_c).norm(), RF(QQ(r_c)**2 + QQ(s_c)**2).sqrt().str(digits=15)))
    prod = det_phi*det_conj
    golden_op = (identity_matrix(QQ, H) - Matrix(QQ, B) - Matrix(QQ, B)**2).det()
    P_("  det(I - phi B) * det(I + B/phi) = %s ;  det(I - B - B^2) = %s ; equal: %s"
       % (prod, golden_op, bool(K(prod) == K(golden_op))))
    P_("  Galois conjugate of det(I - phi B) equals det(I + B/phi): %s"
       % bool(det_conj == det_phi.galois_conjugate() if hasattr(det_phi, "galois_conjugate") else K.hom([-r5])(det_phi) == det_conj))
    rows.append({"p": int(p), "H": int(H), "r": int(r_c), "s": int(s_c),
                 "det_product": str(prod), "det_I_minus_B_minus_B2": str(golden_op),
                 "matches_chapter": bool(ok_chapter),
                 "det_I_minus_phiB": str(det_phi), "det_I_plus_B_over_phi": str(det_conj),
                 "det_I_minus_phiB_numeric": nphi.str(digits=25),
                 "det_I_plus_B_over_phi_numeric": ncnj.str(digits=25)})
    P_("")

P_("(3)  THE TWO GOLDEN POINTS IN THE TEMPERATURE COORDINATE x = 2^s + 2^{1-s}")
edge = 2*RF(2).sqrt()
phin = (1 + RF(5).sqrt())/2
for label, xv in [("x = 1/phi  (u = phi)", 1/phin), ("x = -phi   (u = -1/phi)", -phin),
                  ("x = 3      (photon)", RF(3)), ("x = 1      (electron anchor)", RF(1))]:
    inside = bool(abs(xv) <= edge)
    if inside:
        tau_ = (xv/edge).arccos()/RF(2).log()
        P_("  %-26s x = %s  inside Deligne disc: s = 1/2 + i*%s" % (label, xv.str(digits=18), tau_.str(digits=18)))
    else:
        sv = ((xv + (xv**2 - 8).sqrt())/2).log()/RF(2).log()
        P_("  %-26s x = %s  s = %s (real)" % (label, xv.str(digits=18), sv.str(digits=18)))
P_("  2 sqrt2 (Deligne edge) = %s" % edge.str(digits=18))
P_("")

P_("(4)  THE ELECTRON ANCHOR x = 1 AT LEVEL 197")
B = BrandtModule(197).hecke_matrix(2); H = B.nrows()
cp = RQ(B.charpoly().list()); Pu = cp.reverse()          # det(I - uB)
dP = Pu.derivative()
u1 = RF(1)
detI = Pu(1)
P_("  H(197) = %d ; det(I - B) = charpoly(1) = %s" % (H, detI))
if detI != 0:
    ZmH = -u1*RF(dP(1))/RF(Pu(1))
    P_("  Z_197(x=1) - H = -u dlog det(I-uB)/du at u=1 = %s" % ZmH.str(digits=25))
    P_("  Z_197(x=1)                                  = %s" % (ZmH + RF(H)).str(digits=25))
    P_("  anchor condition n_e = 0 requires b + delta + c[Z - H] = 0 ; Z - H = 0 ?  %s" % bool(ZmH == 0))
P_("  Ward/Eisenstein factor 1 - 3u at u = 1 = %s  (lepton domain is u < 1/3, i.e. Re s > 1)" % RF(1 - 3*u1).str(digits=6))
tau_e = (RF(1)/(2*RF(2).sqrt())).arccos()/RF(2).log()
s_e = CF(RF(1)/2, tau_e)
t_e = CF(2)**(-s_e); r_e = CF(2).sqrt()*t_e
u_from_t = t_e/(1 + 2*t_e**2)
P_("  s(x=1) = 1/2 + i %s ; t = 2^{-s} = %s ; r = sqrt2 t = %s"
   % (tau_e.str(digits=18), t_e.str(digits=18), r_e.str(digits=18)))
P_("  |t/(1+2t^2) - 1| = %.3e  (u = 1 recovered from the complex t)" % RF(abs(u_from_t - 1)))
P_("  |r| = %s (= 1 on the critical line: 2^{1/2-s} has modulus 2^0 = 1)" % RF(abs(r_e)).str(digits=18))
roots = cp.roots(RF, multiplicities=True)
occ = CF(0)
for lam, m in roots:
    occ += m*(lam*t_e - 4*t_e**2)/(1 - lam*t_e + 2*t_e**2)
jac = (1 - 2*t_e**2)/(1 + 2*t_e**2)
ZmH_gas = (occ + 4*RF(H)*t_e**2/(1 + 2*t_e**2))/jac
P_("  sum_a N_a at s = 1/2 + i tau (complex)      = %s" % occ.str(digits=20))
P_("  Z - H from the occupation formula           = %s" % ZmH_gas.str(digits=20))
P_("  |Z - H (occupation) - Z - H (resolvent)|    = %.3e" % RF(abs(ZmH_gas - ZmH)))
for pp in [167, 197, 263, 349]:
    Bp = BrandtModule(pp).hecke_matrix(2); Hp = Bp.nrows()
    cpp = RQ(Bp.charpoly().list()); Pup = cpp.reverse(); dPp = Pup.derivative()
    if Pup(1) != 0:
        exact = -QQ(dPp(1))/QQ(Pup(1))
        P_("  level %d: det(I - B) = %s = %s ; P'(1) = %s ; Z(x=1) - H = %s = %s"
           % (pp, Pup(1), factor(Pup(1)), dPp(1), exact, RF(exact).str(digits=20)))
    else:
        P_("  level %d: det(I - B) = 0 (x = 1 is an eigenvalue)" % pp)
unitfrac = 0; tot_c = 0; hits = []
for pp in prime_range(11, 400):
    Bp = BrandtModule(pp).hecke_matrix(2)
    cpp = RQ(Bp.charpoly().list()); Pup = cpp.reverse(); dPp = Pup.derivative()
    if Pup(1) == 0: continue
    tot_c += 1
    e = -QQ(dPp(1))/QQ(Pup(1))
    if abs(e.numerator()) == 1:
        unitfrac += 1; hits.append((int(pp), str(e)))
P_("  control over primes 11 <= p < 400: Z(x=1) - H is a unit fraction +-1/k at %d of %d levels: %s"
   % (unitfrac, tot_c, hits))

P_("")
P_("(4b) THE ELECTRON ANCHOR OCCUPATION AT LEVEL 167 SPLIT BY SECTOR (Eisenstein / orbit-a / orbit-b)")
B167 = BrandtModule(167).hecke_matrix(2); cp167 = RQ(B167.charpoly().list())
Qa = RQ.gen()**2 + RQ.gen() - 1
Qb = (cp167 // (RQ.gen() - 3)) // Qa
P_("    charpoly = (T-3) (T^2+T-1) Q_b(T) exact: %s" % bool(cp167 == (RQ.gen()-3)*Qa*Qb))
P_("    Q_b(1) = %s (= -L_8) ; Q_b'(1) = %s (= the proton phase-lock factor of 7.2.2)" % (Qb(1), Qb.derivative()(1)))
P_("    Q_a(1) = %s ; Q_a'(1) = %s (= n_c, the Yukawa-bridge value of 7.8.3c)" % (Qa(1), Qa.derivative()(1)))
eis = QQ(1)/(1 - 3); oa = QQ(Qa.derivative()(1))/QQ(Qa(1)); ob = QQ(Qb.derivative()(1))/QQ(Qb(1))
P_("    cp'(1)/cp(1) = 1/(1-3) + Q_a'(1)/Q_a(1) + Q_b'(1)/Q_b(1) = %s + %s + %s = %s"
   % (eis, oa, ob, eis + oa + ob))
P_("    direct cp'(1)/cp(1) = %s ; equal: %s"
   % (QQ(cp167.derivative()(1))/QQ(cp167(1)), bool(eis + oa + ob == QQ(cp167.derivative()(1))/QQ(cp167(1)))))
P_("    Z_167(x=1) - H = cp'(1)/cp(1) - H = %s" % (eis + oa + ob - 15))
P_("")
P_("(5)  THE CRITICAL-LINE TEMPERATURE OF AN EIGENVALUE IS ITS SATAKE ANGLE / log 2")
P_("  lambda = 2 sqrt2 cos(theta) (Satake, receipt 137) and x = 2 sqrt2 cos(tau log 2) on s = 1/2 + i tau")
P_("  => tau = theta / log 2 for every cuspidal eigenvalue")
theta137 = {"-phi": RF("2.179813245556"), "1/phi": RF("1.350511052940")}
for label, xv in [("x = 1/phi", 1/phin), ("x = -phi", -phin)]:
    tau_ = (xv/edge).arccos()/RF(2).log()
    th = tau_*RF(2).log()
    key = "1/phi" if label.endswith("1/phi") else "-phi"
    P_("  %-12s tau = %s   theta = tau log2 = %s   receipt 137 theta_2(%s) = %s   |diff| = %.3e"
       % (label, tau_.str(digits=18), th.str(digits=18), key, theta137[key].str(digits=13), RF(abs(th - theta137[key]))))
for pp in [167, 197, 263, 349]:
    Bp = BrandtModule(pp).hecke_matrix(2)
    rts = RQ(Bp.charpoly().list()).roots(RF, multiplicities=True)
    nin = 0; maxerr = RF(0)
    for lam, m in rts:
        if abs(lam) <= edge:
            nin += m
            th = (lam/edge).arccos(); tau_ = th/RF(2).log()
            sv = CF(RF(1)/2, tau_)
            xv = CF(2)**sv + CF(2)**(1 - sv)
            maxerr = max(maxerr, RF(abs(xv - lam)))
    P_("  level %d: %d of %d eigenvalues inside the Deligne disc; max |x(1/2 + i theta/log2) - lambda| = %.3e"
       % (pp, nin, Bp.nrows(), maxerr))

P_("")
P_("(6)  THE GOLDEN-CLOSURE NORM det(I - B - B^2) = (-1)^H prod_a (lambda_a^2 + lambda_a - 1)")
P_("  the Eisenstein eigenvalue 3 contributes Q_a(3) = 3^2 + 3 - 1 = 11 = beta_0 at every level")
for pp in [167, 197, 263, 349]:
    Bp = BrandtModule(pp).hecke_matrix(2); Hp = Bp.nrows()
    gp = (identity_matrix(QQ, Hp) - Matrix(QQ, Bp) - Matrix(QQ, Bp)**2).det()
    tot = (-1)**Hp*gp
    cusp = tot/11 if gp != 0 else 0
    P_("  level %d: det(I-B-B^2) = %s = %s ; prod_a Q_a(lambda_a) = %s ; cuspidal part (divide by 11) = %s"
       % (pp, gp, factor(gp) if gp != 0 else "0", tot, cusp))
cnt = 0; tot_p = 0
for pp in prime_range(11, 400):
    Bp = BrandtModule(pp).hecke_matrix(2); Hp = Bp.nrows()
    gp = (identity_matrix(QQ, Hp) - Matrix(QQ, Bp) - Matrix(QQ, Bp)**2).det()
    tot_p += 1
    if gp % 11 == 0: cnt += 1
P_("  control: det(I - B - B^2) divisible by 11 at %d of %d primes 11 <= p < 400 (forced by the Eisenstein mode)" % (cnt, tot_p))

P_("")
P_("(7)  THE NINE HEEGNER NUMBERS OF 7.2.10 AND KOHNEN'S SIGN CONDITION (Link 10)")
P_("  d (Heegner number) | D | (D/167) | 167 in Q(sqrt D) | 7.2.10 class | 7.3.1b reading")
kohnen = {-3: "cell (c(3) = 0)", -4: "cell (c(4) = 0)", -7: "cell (c(7) = 0)", -8: "cell (c(8) = 0)",
          -11: "cell (c(11) = 0)", -19: "cell (c(19) = 0)", -43: "rung -1 (c(43) = -1/phi)",
          -67: "rung +2 (c(67) = phi^2)", -163: "multiplier 2 (c(163) = 2)"}
for D, d in [(-3,3), (-4,1), (-7,7), (-8,2), (-11,11), (-19,19), (-43,43), (-67,67), (-163,163)]:
    P_("  d = %3d | D = %4d | (D/167) = %+d | %-6s | %-9s | %s"
       % (d, D, kronecker(D, 167), "split" if kronecker(D,167) == 1 else "inert",
          "lands" if kronecker(D,167) == -1 else "misses", kohnen[D]))
P_("  6 of 9 inert (the 'lands' set of 7.2.10) = the vacuum cells of Link 5/10; 3 split = Heegner rungs")

os.makedirs("_out", exist_ok=True)
open("_out/86_golden_points_are_critical_line_temperatures.txt", "w").write("\n".join(lines) + "\n")
json.dump({"rows": rows,
           "electron_anchor": {"level": 197, "det_I_minus_B": str(detI),
                               "Z_minus_H_at_x1": ZmH.str(digits=30) if detI != 0 else None,
                               "tau": tau_e.str(digits=30)}},
          open("_out/86_golden_points_are_critical_line_temperatures.json", "w"), indent=1, default=str)
