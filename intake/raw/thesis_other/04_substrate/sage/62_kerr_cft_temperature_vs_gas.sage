# 62_kerr_cft_temperature_vs_gas.sage  (2026-09-06)
# The cell's Kerr/CFT data (Ch4 section 4.1.4d closed forms) against the Hartnoll-Yang
# temperature coordinate of the lepton Banach equation (receipt 07_mass_spectrum/sage/77).
# Blocks:
#  (1) Kerr/CFT closed forms recomputed from (r0/a): S_BH = 2 pi J (r0/a), 2 pi T = n_s (a/r0),
#      c = 12 J (r0/a)^2 / n_s, at d = 4..16, both parities.
#  (2) the gas coordinate x_q(s) = q^s + q^(1-s) at the place q: minimum 2 sqrt q at s = 1/2,
#      value q+1 at s = 1 and s = 0, and u = 1/x at s = 1 against the Ollivier curvature quantum
#      1/(q+1) of the (q+1)-regular graph B_q(167).
#  (3) the Eisenstein/Ward factor at the place 2: 1 - 3u, (1-t)(1-2t), and the p = 2 local Euler
#      factor of zeta(s) zeta(s-1); its zeros against the Satake chemical potentials mu = log alpha / s.
#  (4) integer-relation tests, stated before the run:
#      H1  2 pi T_i = 3 sqrt 5  equals  s_mu - 1
#      H2  1/T_i = 2 pi/(3 sqrt 5)  equals  2 log phi
#      H3  s_tau - s_mu, s_mu, s_tau algebraic of degree <= 6 with coefficients < 10^4
#      H4  Cardy entropy at one quantum 2 pi/sqrt 5 a rational combination of
#          {1, log phi, log(2+sqrt3), pi, log 2}
#      Acceptance: |P(v)| < 1e-25 at 30 working digits and max|coeff| < 1e4.
import json, os
from sage.all import *

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out")
os.makedirs(OUT, exist_ok=True)
R = RealField(200)
rec = {}

print("=" * 78)
print("(1) KERR/CFT CLOSED FORMS, EQUAL SPINS")
print("  d   parity  n_s   (r0/a)^2        2 pi T_i        c_i/J_i      S_BH/J_i")
rows1 = []
for d in range(4, 17):
    even = (d % 2 == 0)
    n_s = (d - 2) // 2 if even else (d - 1) // 2
    r2 = QQ(1)/(d - 3) if even else QQ(2)/(d - 3)
    ra = sqrt(AA(r2))
    twopiT = n_s / ra
    cJ = 12 * r2 / n_s
    SJ = 2 * ra
    print("  %-3d %-7s %-4d  %-14s  %-14s  %-11s  %s"
          % (d, "even" if even else "odd", n_s, r2, AA(twopiT).n(digits=12), cJ, (2 * pi * ra).n(digits=12)))
    rows1.append(dict(d=int(d), n_s=int(n_s), r0a_sq=str(r2), two_pi_T=str(AA(twopiT).n(digits=20)), c_over_J=str(cJ)))
rec["kerr_cft"] = rows1
T_i = R(3) * R(5).sqrt() / (2 * R(pi))
twopiT_cell = R(3) * R(5).sqrt()
print("  cell (d=8, n_s=3): (r0/a)^2 = 1/5,  T_i = %s,  2 pi T_i = %s,  c_i/J_i = 4/5,  S_BH/J_i = %s"
      % (T_i.str(digits=15), twopiT_cell.str(digits=15), (2 * R(pi) / R(5).sqrt()).str(digits=15)))

print("=" * 78)
print("(2) THE GAS COORDINATE x_q(s) = q^s + q^(1-s) AT EACH FORCE FREQUENCY")
print("  q   graph degree q+1   x_q(1)   x_q(1/2) = 2 sqrt q   u = 1/x_q(1)   Ollivier quantum 1/(q+1)")
rows2 = []
for q in [2, 3, 5, 7, 11, 13]:
    xq1 = q + 1
    xq_half = 2 * sqrt(AA(q))
    u1 = QQ(1)/(q + 1)
    print("  %-3d %-17d %-8d %-21s %-14s %s"
          % (q, q + 1, xq1, xq_half.n(digits=12), u1, QQ(1)/(q + 1)))
    rows2.append(dict(q=int(q), degree=int(q + 1), x_at_s1=int(xq1), x_at_half=str(xq_half.n(digits=20)),
                      u_at_s1=str(u1), ollivier_quantum=str(QQ(1)/(q + 1))))
rec["gas_coordinate"] = rows2
var('s q0')
xq = q0 ** s + q0 ** (1 - s)
print("  x_q(s) - x_q(1-s) identically zero: %s" % bool((xq - xq.subs(s=1 - s)).simplify_full() == 0))
print("  d/ds x_q(s) at s = 1/2 is zero: %s" % bool(xq.derivative(s).subs(s=QQ(1)/2).simplify_full() == 0))
print("  x_q(1) = q + 1 = Perron eigenvalue of B_q(167) = graph degree, u(s=1) = 1/(q+1) = Ollivier quantum")

print("=" * 78)
print("(3) THE EISENSTEIN / WARD FACTOR AT THE PLACE 2")
var('t u')
ward_u = 1 - 3 * u
ward_t = (1 - t) * (1 - 2 * t)
print("  (1-t)(1-2t) expanded: %s" % ward_t.expand())
print("  1 - 3u with u = t/(1+2t^2):  %s" % ((1 - 3 * (t / (1 + 2 * t ** 2))).simplify_full()))
print("  (1 - 3u)*(1+2t^2) == (1-t)(1-2t): %s"
      % bool(((1 - 3 * (t / (1 + 2 * t ** 2))) * (1 + 2 * t ** 2) - ward_t).simplify_full() == 0))
print("  1 - 3u with u = 1/(2^s + 2^(1-s)) at s = 0: %s ; at s = 1: %s"
      % ((1 - 3 / (2 ** R(0) + 2 ** R(1))), (1 - 3 / (2 ** R(1) + 2 ** R(0)))))
print("  p=2 local Euler factor of zeta(s) zeta(s-1) is [(1 - 2^-s)(1 - 2^(1-s))]^-1 = [(1-t)(1-2t)]^-1")
print("  Eisenstein Satake pair at p = 2: (alpha, beta) = (p, 1) = (2, 1)")
for alpha, lab in [(2, "alpha = 2"), (1, "beta = 1")]:
    if alpha > 1:
        s0 = R(alpha).log() / R(2).log()
        print("    %s : factor 1 - alpha 2^-s vanishes at s = %s ; chemical potential mu = log(alpha)/s = %s = log 2 = eps_2 (BE threshold)"
              % (lab, s0.str(digits=12), (R(alpha).log() / s0).str(digits=12)))
    else:
        print("    %s : factor 1 - 2^-s vanishes at s = 0 ; mu = log(1)/s = 0 (Julia's neutral mode; BE divergence as s -> 0)" % lab)
print("  the two zeros s = 0, 1 are exchanged by s -> 1-s ; the fixed point s = 1/2 has x = 2 sqrt 2 = %s (Deligne edge)"
      % (2 * R(2).sqrt()).str(digits=15))
rec["ward_factor"] = dict(zeros_s=[int(0), int(1)], fixed_point="1/2", x_at_fixed_point=(2 * R(2).sqrt()).str(digits=20))

print("=" * 78)
print("(4) THE LEPTON TEMPERATURES AND THE INTEGER-RELATION TESTS")
def s_of_x(x):
    return (log((x + sqrt(x ** 2 - 8)) / 2) / log(R(2)))
phi = (1 + R(5).sqrt()) / 2
xs = {"photon": R(3), "muon": phi ** R("11.079525650466535666371049665251208843166737521840241308524599727"),
      "tau": phi ** R("16.944701601623344511232818051510142509144270060853658600838028616")}
tab = {}
for k in ["photon", "muon", "tau"]:
    x = xs[k]
    sv = s_of_x(x)
    tab[k] = sv
    print("  %-8s x = %-22s s = %-22s beta = s - 1/2 = %-22s T_gas = 1/beta = %s"
          % (k, x.str(digits=16), sv.str(digits=16), (sv - R(0.5)).str(digits=16), (1 / (sv - R(0.5))).str(digits=14)))
tau_e = arccos(R(1) / (2 * R(2).sqrt())) / R(2).log()
print("  electron x = 1 : s = 1/2 + i tau, tau = %s ; cos^2(tau log 2) = %s"
      % (tau_e.str(digits=16), (cos(tau_e * R(2).log()) ** 2).str(digits=12)))

def algdep_report(name, val, dmax=6):
    v = R(val)
    best = None
    for d in range(1, dmax + 1):
        P = algdep(v, d)
        res = abs(P(v))
        mc = max(abs(cc) for cc in P.coefficients())
        if best is None or float(res) < float(best[2]):
            best = (d, P, res, mc)
        if float(res) < 1e-40 and float(mc) < 1e4:
            print("    %-34s RELATION d=%d  %s   |P| = %s   max|c| = %s" % (name, d, P, res.str(digits=3), mc))
            return dict(name=str(name), value=R(val).str(digits=40), relation=str(P), degree=int(d), residual=res.str(digits=3))
    d, P, res, mc = best
    print("    %-34s NO RELATION (best d=%d  |P| = %s  max|c| = %s)" % (name, d, res.str(digits=3), mc))
    return dict(name=str(name), value=R(val).str(digits=40), relation=None, best_degree=int(d),
                best_poly=str(P), best_residual=res.str(digits=3), best_maxcoeff=str(mc))
print("  H1  2 pi T_i = 3 sqrt 5 = %s  vs  s_mu - 1 = %s" % (twopiT_cell.str(digits=16), (tab["muon"] - 1).str(digits=16)))
print("      difference = %s   ratio = %s" % ((twopiT_cell - (tab["muon"] - 1)).str(digits=12),
                                              (twopiT_cell / (tab["muon"] - 1)).str(digits=16)))
print("      equal: %s" % bool(abs(twopiT_cell - (tab["muon"] - 1)) < R(10) ** (-20)))
print("  H2  1/T_i = %s  vs  2 log phi = %s   difference = %s   equal: %s"
      % ((1 / T_i).str(digits=16), (2 * phi.log()).str(digits=16), (1 / T_i - 2 * phi.log()).str(digits=12),
         bool(abs(1 / T_i - 2 * phi.log()) < R(10) ** (-20))))
print("  H3  algdep on the gas temperatures:")
rel = []
rel.append(algdep_report("s_mu", tab["muon"]))
rel.append(algdep_report("s_tau", tab["tau"]))
rel.append(algdep_report("s_tau - s_mu", tab["tau"] - tab["muon"]))
rel.append(algdep_report("s_mu - 2 pi T_i", tab["muon"] - twopiT_cell))
rel.append(algdep_report("s_tau / s_mu", tab["tau"] / tab["muon"]))
print("  H4  Cardy entropy at one quantum, 2 pi / sqrt 5 = %s" % ((2 * R(pi) / R(5).sqrt()).str(digits=16)))
S1 = 2 * R(pi) / R(5).sqrt()
rel.append(algdep_report("S_BH(J=1) = 2 pi/sqrt5", S1))
rel.append(algdep_report("S_BH(J=1) / log(2+sqrt3)", S1 / (R(2) + R(3).sqrt()).log()))
rel.append(algdep_report("S_BH(J=1) / log phi", S1 / phi.log()))
rel.append(algdep_report("S_BH(J=1) / log 2", S1 / R(2).log()))
kstar = R("-0.217613107814716235233196101520432217246489979")
rel.append(algdep_report("kappa* / log phi", kstar / phi.log()))
rel.append(algdep_report("kappa* / log(2+sqrt3)", kstar / (R(2) + R(3).sqrt()).log()))
rel.append(algdep_report("kappa* * 2 pi T_i", kstar * twopiT_cell))
rec["relations"] = rel
rec["temperatures"] = {str(k): v.str(digits=25) for k, v in tab.items()}
rec["electron_tau"] = tau_e.str(digits=25)
json.dump(rec, open(os.path.join(OUT, "62_kerr_cft_temperature_vs_gas.json"), "w"), indent=1)
print("=" * 78)
print("written: _out/62_kerr_cft_temperature_vs_gas.json")
