# 160_temperature_coordinate_is_the_tree_parameter.sage  (2026-09-06)
# The lepton Banach temperature coordinate x = 2^s + 2^{1-s} (receipt 07/77, Ch7 7.3.1c) against
# Chapter 11 section 11.1's tree parameter lambda(s) = q^s + q^{1-s} at q = 2 (receipt 97) and against
# BrandtUnitary's U(t) = e^{-iSt} (photon e^{-3it}).
#   (1) the 15 eigenvalues of B_2(167) in s, recomputed (independent of receipt 97);
#   (2) the four mass points x in {3, 1, m_mu/m_e, m_tau/m_e} in the same coordinate;
#   (3) the p = 2 fugacity z_a(s) = alpha_a 2^{-s} = 2^{1/2-s} e^{i theta_a}: |z| = 1 on Re s = 1/2,
#       |z| < 1 for Re s > 1/2; the condensation condition |z_a| = 1 and arg z_a = 0 is tau = t_a;
#   (4) the electron anchor x = 1 (u = 1): exact value of every factor of det(I - uB) there,
#       in Q(sqrt5) for the golden factor;
#   (5) the golden factor P_a(u) = 1 + u - u^2 and the solutions of P_a(u) = 1;
#   (6) heat kernel Tr e^{-tau S} (RHClose/BrandtUnitary heat_trace_pos) against det(I - uB)
#       at the same level, as two partition functions of one spectrum.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s); lines.append(str(s))

R = RealField(220); C = ComplexField(220)
K.<r5> = QuadraticField(5); phi = (1 + r5)/2
Bm = BrandtModule(167); B = Bm.hecke_matrix(2); H = B.nrows()
log2 = R(2).log()

# ---------- (1) the 15 eigenvalues in the tree parameter s
P("(1) EIGENVALUES OF B_2(167) IN lambda(s) = 2^s + 2^{1-s}")
evs = sorted([R(e) for e in matrix(RDF, B).eigenvalues()], reverse=True)
rows1 = []
for lam in evs:
    if abs(lam) <= 2*R(2).sqrt():
        theta = (lam/(2*R(2).sqrt())).arccos()
        t = theta/log2
        srep = "1/2 + %.12f i" % t
        series = "principal"
        chk = 2*R(2).sqrt()*(t*log2).cos()
    else:
        # real s: 2^s = (lam + sqrt(lam^2-8))/2
        two_s = (lam + (lam^2 - 8).sqrt())/2
        s = two_s.log()/log2
        t = R(0); theta = R(0)
        srep = "%.12f" % s
        series = "trivial/complementary"
        chk = R(2)^s + R(2)^(1-s)
    rows1.append({"lambda": str(lam.n(digits=15)), "series": series, "s": srep,
                  "t": str(t.n(digits=15)), "theta": str(theta.n(digits=15)),
                  "roundtrip_err": str(abs(chk - lam).n(digits=3))})
    P("  lambda = %14.12f  %-22s s = %-24s theta = %.12f  |x(s)-lambda| = %.2e"
      % (lam, series, srep, theta, abs(chk - lam)))

# ---------- (2) the mass points in the same coordinate
P("")
P("(2) MASS POINTS x = m/m_e IN THE SAME COORDINATE")
me = R("0.51099895069")
pts = [("photon", R(3)), ("electron anchor", R(1)),
       ("muon", R("105.6583755")/me), ("tau", R("1776.86")/me)]
rows2 = []
for nm, x in pts:
    if abs(x) <= 2*R(2).sqrt():
        tau = (x/(2*R(2).sqrt())).arccos()/log2
        srep = "1/2 + %.12f i" % tau; reg = "critical line"
        r_mod = R(1)
    else:
        two_s = (x + (x^2 - 8).sqrt())/2; s = two_s.log()/log2
        srep = "%.12f" % s; reg = "real axis"; tau = R(0)
        r_mod = R(2)^(R(1)/2 - s)
    rows2.append({"name": nm, "x": str(x.n(digits=16)), "s": srep, "regime": reg,
                  "abs_r_at_p2": str(r_mod.n(digits=16))})
    P("  %-16s x = %18.12f   s = %-24s %-14s |r| = |2^{1/2-s}| = %.12e" % (nm, x, srep, reg, r_mod))
P("  Deligne edge x = 2 sqrt2 = %.15f ; |x| <= 2 sqrt2 <=> Re s = 1/2 <=> |r| = 1" % (2*R(2).sqrt()))

# ---------- (3) fugacity at the place 2 and the condensation points
P("")
P("(3) FUGACITY z_a(s) = alpha_a 2^{-s} AT p = 2 ; CONDENSATION z_a = 1 <=> tau = t_a <=> x = lambda_a")
tau_e = (R(1)/(2*R(2).sqrt())).arccos()/log2
P("  electron tau_e = %.15f  (cos^2(tau_e log2) = %.15f)" % (tau_e, ((tau_e*log2).cos())^2))
rows3 = []
for lam in evs:
    if abs(lam) > 2*R(2).sqrt(): continue
    theta = (lam/(2*R(2).sqrt())).arccos(); t_a = theta/log2
    z = C(0, theta - tau_e*log2).exp()          # fugacity at s = 1/2 + i tau_e
    rows3.append({"lambda": str(lam.n(digits=15)), "t_a": str(t_a.n(digits=15)),
                  "t_a_minus_tau_e": str((t_a - tau_e).n(digits=15)),
                  "arg_z_at_tau_e": str((theta - tau_e*log2).n(digits=15)),
                  "abs_z": str(abs(z).n(digits=15))})
    P("  lambda = %14.12f  t_a = %.12f  t_a - tau_e = %+.12f  arg z(tau_e) = %+.12f  |z| = %.15f"
      % (lam, t_a, t_a - tau_e, theta - tau_e*log2, abs(z)))
for nm, x in (("muon", R("105.6583755")/me), ("tau", R("1776.86")/me)):
    two_s = (x + (x^2 - 8).sqrt())/2; s = two_s.log()/log2
    P("  %-5s s = %.12f  |z_a| = 2^{1/2-s} = %.12e  (same modulus for every mode a)" % (nm, s, R(2)^(R(1)/2 - s)))

# ---------- (4) the electron anchor u = 1 : every factor of det(I - uB)
P("")
P("(4) det(I - uB) AT THE ELECTRON ANCHOR u = 1/x = 1")
u = polygen(QQ, 'u')
cp = B.charpoly()
fac = cp.factor()
P("  charpoly(B_2(167)) factors: %s" % fac)
detIB = (identity_matrix(QQ, H) - B).det()
P("  det(I - B) = %s = charpoly(1) = %s" % (detIB, cp(1)))
# golden factor of det(I - uB) : reverse of T^2 + T - 1
Pa = 1 + u - u^2
P("  golden factor of det(I - uB) = u^2 * (T^2+T-1)|_{T=1/u} * (-1) = %s" % Pa)
P("  = (1 - u/phi)(1 + u phi) checked in Q(sqrt5): %s"
  % bool(((1 - u/K(phi))*(1 + u*K(phi))).change_ring(K) == Pa.change_ring(K)))
P("  P_a(1) = %s   P_a(0) = %s   Eisenstein factor (1 - 3u) at u = 1 : %s" % (Pa(1), Pa(0), 1 - 3*1))
T = cp.parent().gen()
Qb = cp.quo_rem((T^2 + T - 1)*(T - 3))[0]
P("  orbit-b factor Q_b(T), degree %d ; its reverse at u = 1 = %s" % (Qb.degree(), Qb(1)*(-1)^Qb.degree()))
P("  product check: det(I - B) == (1-3)*P_a(1)*rev(Q_b)(1) : %s"
  % bool(detIB == (1 - 3)*Pa(1)*((-1)^Qb.degree()*Qb(1))))

# ---------- (5) where the golden factor equals its vacuum value
P("")
P("(5) SOLUTIONS OF P_a(u) = 1")
P("  P_a(u) - 1 = %s ; roots u = %s" % (Pa - 1, (Pa - 1).roots(multiplicities=False)))
P("  u = 1 <=> x = 1 <=> the electron anchor ; u = 0 <=> x = infinity")
P("  roots of P_a(u) = 0 : u = %s  (= phi and -1/phi)" % Pa.roots(ring=K, multiplicities=False))

# ---------- (6) two partition functions of one spectrum
P("")
P("(6) Tr e^{-tau S} (heat, RHClose/BrandtUnitary) VS 1/det(I - uB) (linear, Ch7 7.3.1c) AT 167")
rows6 = []
for tau in (R("0.1"), R("0.5"), R(1), R(2)):
    Z_heat = sum((-tau*lam).exp() for lam in evs)
    rows6.append({"tau": str(tau), "Tr_exp_minus_tau_S": str(Z_heat.n(digits=18))})
    P("  tau = %-5s Tr e^{-tau S} = %.15f" % (tau, Z_heat))
for xx, nm in ((R(4), "x = 4"), (R("105.6583755")/me, "muon x"), (R("1776.86")/me, "tau x")):
    uu = 1/xx
    dl = prod(1 - uu*lam for lam in evs)
    P("  %-10s u = %.12e  det(I - uB) = %.15f  -log det = %.15f" % (nm, uu, dl, -dl.log()))

rec = {"date": "2026-09-06", "level": 167, "eigen_s": rows1, "mass_points": rows2,
       "fugacity": rows3, "det_at_u1": {"det_I_minus_B": int(detIB), "P_a": str(Pa),
       "P_a_at_1": int(Pa(1)), "roots_of_Pa_eq_1": [str(z) for z in (Pa-1).roots(multiplicities=False)]},
       "heat": rows6, "tau_electron": str(tau_e.n(digits=18))}
open(os.path.join(OUT, "160_temperature_coordinate_is_the_tree_parameter.txt"), "w").write("\n".join(lines) + "\n")
json.dump(rec, open(os.path.join(OUT, "160_temperature_coordinate_is_the_tree_parameter.json"), "w"), indent=1, default=str)
print("wrote _out/160_*")
