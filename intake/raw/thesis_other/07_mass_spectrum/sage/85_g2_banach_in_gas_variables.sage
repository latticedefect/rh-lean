# 85_g2_banach_in_gas_variables.sage (2026-09-06)
# The Class-B (g-2) Banach polynomial of Ch7 7.5.5 in the gas variables of 7.3.1c.
# Extends 07_mass_spectrum/sage/09_lepton_g2.sage (polynomial, digits, mu) and
# 07_mass_spectrum/sage/77_banach_variable_is_the_hecke_temperature.sage (x = 2^s + 2^{1-s}).
# Computes, at p = 197, 263, 349: the g-2 root q*, its fugacity/temperature coordinates
# (x = 1/q, s, beta, t, r), the Ward/Eisenstein factor 1 - 3q*, the effective action
# A(q) = log det(I - qB) + mu q - (144 + delta) log q whose stationarity is the polynomial,
# A'' at the root, the sign of the log-determinant term (statistics), the Chapter-10 form
# in z = 1/q, and the total 2-gas occupation at the g-2 temperature.
# Output: _out/85_*.txt / .json
import json, os
RF = RealField(300); CF = ComplexField(300)
lines = []
def P_(s=""):
    print(s); lines.append(str(s))

alpha_inv = RF("137.035999084")
alpha = 1/alpha_inv
mu = RF(288)*RF.pi()*alpha_inv   # 288 pi / alpha, alpha = 1/alpha_inv
schwinger = alpha/(2*RF.pi())

g2_digits = {197: [-53, 97, 60, 87, 52, 14, -45, 94],
             263: [134, -85, 19, 6, 59, 90, -70, 9],
             349: [0, 0, 0, 0, 0, 0, 0, 0]}
names = {197: "electron", 263: "muon", 349: "tau"}
meas  = {197: RF("0.00115965218128"), 263: RF("0.00116592061"), 349: None}

Rq = PolynomialRing(QQ, 'q'); q = Rq.gen()
rows = []
P_("mu = 288 pi / alpha = 288 pi alpha_inv = %s" % mu.str(digits=25))
P_("  (09_lepton_g2.sage codes mu = 288*pi/alpha_inv = %s, which is 288 pi alpha)" % (RF(288)*RF.pi()/alpha_inv).str(digits=25))
P_("Schwinger alpha/(2 pi) = %s" % schwinger.str(digits=25))
P_("2 sqrt 2 (Deligne edge, x at s = 1/2) = %s" % (2*RF(2).sqrt()).str(digits=25))
P_("")

for p in [197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()
    cp = Rq(B.charpoly().list())
    Pq = cp.reverse()                      # det(I - q B)
    dP = Pq.derivative(q); d2P = dP.derivative(q)
    delta = sum(QQ(g2_digits[p][k])/QQ(240)**(k+1) for k in range(8))
    C = RF(144) + RF(delta)

    Fpoly = q*dP + mu.exact_rational()*q*Pq - C.exact_rational()*Pq
    dFpoly = Fpoly.derivative(q)
    def F(v):  return v*RF(dP(v)) + mu*v*RF(Pq(v)) - C*RF(Pq(v))
    # method 1: the Banach iteration of 09_lepton_g2.sage
    def Zp(vv):  return RF(H) - vv*RF(dP(vv))/RF(Pq(vv))
    a = schwinger
    for _ in range(6000):
        a_new = schwinger*(1 + (Zp(a) - RF(H) + RF(delta))/RF(144))
        if abs(a_new - a) < RF(2)**(-280): a = a_new; break
        a = a_new
    # method 2: Newton on the polynomial, seeded at the Banach fixed point
    v = a
    for _ in range(200):
        step = RF(Fpoly(v))/RF(dFpoly(v))
        v = v - step
        if abs(step) < RF(2)**(-280): break
    qstar = v
    P_("level %d (%s)  H = %d  deg = %d  delta = %s" % (p, names[p], H, H+1, RF(delta).str(digits=20)))
    P_("  q* (Banach iteration, receipt 09) = %s" % a.str(digits=30))
    P_("  q* (Newton on the polynomial)     = %s" % qstar.str(digits=30))
    P_("  |difference|                     = %.3e" % RF(abs(qstar - a)))
    P_("  |F(q*)|                          = %.3e   F(Schwinger) = %.10e" % (RF(abs(F(qstar))), RF(F(schwinger))))
    P_("  mu * (alpha/2pi) = %s (exactly 144: the Schwinger fugacity is where the source balances the cavity)" % (mu*schwinger).str(digits=25))
    P_("  F(Schwinger) - [q P'(q) - delta P(q)]_{q=alpha/2pi} = %.3e"
       % RF(F(schwinger) - (schwinger*RF(dP(schwinger)) - RF(delta)*RF(Pq(schwinger)))))
    if meas[p] is not None:
        P_("  measured a_l                     = %s   relative difference = %.3e"
           % (meas[p].str(digits=15), RF(abs(qstar - meas[p])/meas[p])))

    # gas coordinates: q is the fugacity u of 7.3.1c;  x = 1/u,  x = 2^s + 2^{1-s}
    x = 1/qstar
    on_line = bool(abs(x) <= 2*RF(2).sqrt())
    if on_line:
        tau_ = (x/(2*RF(2).sqrt())).arccos()/RF(2).log()
        s = CF(RF(1)/2, tau_); t = CF(2)**(-s); r = CF(2).sqrt()*t
    else:
        s = ((x + (x**2 - 8).sqrt())/2).log()/RF(2).log()
        t = RF(2)**(-s); r = RF(2).sqrt()*t
    u_from_t = t/(1 + 2*t**2)
    P_("  x = 1/q*                         = %s" % x.str(digits=25))
    P_("  s (x = 2^s + 2^{1-s})            = %s" % s.str(digits=25))
    P_("  beta = s - 1/2                   = %s" % (s - RF(1)/2).str(digits=25))
    P_("  t = 2^{-s}                       = %s" % t.str(digits=25))
    P_("  r = sqrt2 t = 2^{1/2-s}          = %s" % r.str(digits=25))
    P_("  |t/(1+2t^2) - q*|                = %.3e" % RF(abs(u_from_t - qstar)))
    P_("  Ward/Eisenstein factor 1 - 3 q*  = %s" % (1 - 3*qstar).str(digits=25))
    P_("  Eisenstein response 3q/(1-3q)    = %s" % (3*qstar/(1 - 3*qstar)).str(digits=25))
    P_("  s of the mass ladder at this level for comparison: photon x=3 -> s=1")

    # effective action A(q) = log det(I - qB) + mu q - (144+delta) log q ; A' = 0 is the polynomial
    Aprime = RF(dP(qstar))/RF(Pq(qstar)) + mu - C/qstar
    d2logP = (RF(d2P(qstar))*RF(Pq(qstar)) - RF(dP(qstar))**2)/RF(Pq(qstar))**2
    A2 = d2logP + C/qstar**2
    P_("  A'(q*) = P'/P + mu - (144+delta)/q      = %.3e" % RF(Aprime))
    P_("  (log P)''(q*)                           = %s" % RF(d2logP).str(digits=20))
    P_("  +(144+delta)/q*^2                       = %s" % RF(C/qstar**2).str(digits=20))
    P_("  A''(q*)                                 = %s   sign = %+d" % (RF(A2).str(digits=20), int(sign(A2))))
    P_("  coefficient of log det(I - qB) in A     = +1   (complex boson: Gamma = + log det K)")
    P_("  coefficient of log det(I - uB) in V of 7.3.1c = -c/log(phi)  (complex Grassmann: Gamma = - log det K)")
    P_("  det(I - q* B) = %s   sign = %+d" % (RF(Pq(qstar)).str(digits=20), int(sign(RF(Pq(qstar))))))

    # Chapter 10 coordinate z = 1/q:  A = log det(z I - B) + (H - 144 - delta) log z + mu/z
    zst = 1/qstar
    lhs = RF(Pq(qstar)).log() + mu*qstar - C*qstar.log()
    detzI = RF(cp(zst))
    rhs = detzI.log() + (C - RF(H))*zst.log() + mu/zst
    P_("  A(q*) via log det(I-qB)      = %s" % lhs.str(digits=22))
    P_("  A(q*) via log det(zI-B) form = %s   |diff| = %.3e" % (rhs.str(digits=22), RF(abs(lhs-rhs))))
    P_("  Chapter 10 Gamma_eff(z) = -z + log det(zI - B) + 122 log z ; here coefficient of log z = 144 + delta - H = %s"
       % (C - RF(H)).str(digits=20))

    # occupation at the g-2 temperature: Z_p - H = -q P'/P, and the HY per-mode form with r = sqrt2 t
    ZmH = -qstar*RF(dP(qstar))/RF(Pq(qstar))
    roots = cp.roots(RF, multiplicities=True)
    nroots = sum(m for _, m in roots)
    occ_sum = RF(0); N_list = []
    for lam_r, m in roots:
        D_a = 1 - lam_r*t + 2*t**2
        N_a = (lam_r*t - 4*t**2)/D_a
        N_list.append(N_a.str(digits=18)); occ_sum += m*N_a
    P_("  real Brandt eigenvalues found: %d of H = %d" % (nroots, H))
    occ_poly = -RF(H) + (1 - 2*t**2)/t*RF(cp.derivative()(x))/RF(cp(x))
    P_("  sum_a N_a (per-eigenvalue) = %s ; (from -t dlog det(I-tB+2t^2)/dt) = %s ; |diff| = %.3e"
       % (occ_sum.str(digits=22), occ_poly.str(digits=22), RF(abs(occ_sum - occ_poly))))
    jac = (1 - 2*t**2)/(1 + 2*t**2)
    ZmH_gas = (occ_sum + 4*RF(H)*t**2/(1 + 2*t**2))/jac
    P_("  Z_p - H  (resolvent)   = %s" % ZmH.str(digits=25))
    P_("  Z_p - H  (occupation)  = %s   |diff| = %.3e" % (ZmH_gas.str(digits=25), RF(abs(ZmH - ZmH_gas))))
    P_("  sum_a N_a (bare charged-pair occupation at place 2) = %s" % occ_sum.str(digits=25))
    P_("  mu q* - (144 + delta) - (Z_p - H) = %.3e  (the Banach equation)" % RF(mu*qstar - C - ZmH))
    P_("  log2(2 pi / alpha) = %s ; s - log2(2 pi/alpha) = %.6e"
       % ((2*RF.pi()*alpha_inv).log()/RF(2).log()).str(digits=22) if False else "  log2(2 pi / alpha) = %s ; s - log2(2 pi/alpha) = %.6e"
       % (((2*RF.pi()*alpha_inv).log()/RF(2).log()).str(digits=22), RF(s - (2*RF.pi()*alpha_inv).log()/RF(2).log()) if not on_line else RF(0)))
    P_("")
    rows.append({"p": int(p), "name": names[p], "H": int(H), "delta": str(delta),
                 "q_star": qstar.str(digits=40), "q_star_banach": a.str(digits=40),
                 "x": x.str(digits=30), "s": s.str(digits=30), "beta": (s-RF(1)/2).str(digits=30),
                 "t": t.str(digits=30), "r": r.str(digits=30),
                 "ward_factor": (1 - 3*qstar).str(digits=30),
                 "A_second_derivative": RF(A2).str(digits=30),
                 "log_det_coefficient_in_A": "+1",
                 "log_z_coefficient": (C - RF(H)).str(digits=30),
                 "Z_minus_H": ZmH.str(digits=30),
                 "det_I_minus_qB": RF(Pq(qstar)).str(digits=30)})

os.makedirs("_out", exist_ok=True)
open("_out/85_g2_banach_in_gas_variables.txt", "w").write("\n".join(lines) + "\n")
json.dump({"mu": mu.str(digits=30), "alpha_inv": "137.035999084", "rows": rows},
          open("_out/85_g2_banach_in_gas_variables.json", "w"), indent=1, default=str)
