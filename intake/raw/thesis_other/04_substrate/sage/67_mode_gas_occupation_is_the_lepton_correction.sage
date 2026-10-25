# 67_mode_gas_occupation_is_the_lepton_correction.sage  (2026-09-06)
# Ch4 section 4.6.5 defines the mode gas Z_p(u) = sum_i 1/(1 - u lambda_i) on the spectrum of
# B_2(167) with occupation n_i = u lambda_i/(1 - u lambda_i) = 1/(exp(eps_i) - 1), eps_i = -log(u lambda_i),
# and records the divergence as u -> 1/3 as condensation onto the photon.
# The lepton fixed point of Ch7 section 7.3.1c uses Z_p(x) - H with x = 1/u = phi^n.
# Hypotheses, stated before the run:
#   H1  Z_p(x) - H = sum_a n_a exactly, with n_a the section 4.6.5 occupation at u = phi^{-n};
#   H2  eps_i = -log(u lambda_i) reproduces n_i = 1/(exp(eps_i) - 1) on every positive mode;
#   H3  the divergence of Z_p at u = 1/3 is the vanishing of the Ward factor 1 - 3u, i.e. the
#       photon mode lambda = 3, and the lepton domain u < 1/3 is x > 3;
#   H4  the value of u at the muon and tau roots, and where the physical coupling u = alpha sits.
import json, os
from sage.all import *

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out")
os.makedirs(OUT, exist_ok=True)
RF = RealField(220)
phi = (1 + RF(5).sqrt()) / 2
rec = {}

print("=" * 78)
print("(H1, H2) THE MODE GAS OF SECTION 4.6.5 AT THE VACUUM LEVEL")
B167 = matrix(QQ, BrandtModule(167).hecke_matrix(2))
ev167 = sorted([RF(l) for l, m in B167.charpoly().roots(AA) for _ in range(m)])
print("  spectrum of B_2(167): %s" % [x.str(digits=8) for x in ev167])
for u in [RF(1) / 137, RF(1) / 10, RF(1) / 5]:
    Zp = sum(1 / (1 - u * l) for l in ev167)
    occ = [u * l / (1 - u * l) for l in ev167]
    print("  u = %-12s Z_p = %-18s sum n_i = %-18s Z_p - H = %s   equal: %s"
          % (u.str(digits=8), Zp.str(digits=14), sum(occ).str(digits=14), (Zp - 15).str(digits=14),
             abs(sum(occ) - (Zp - 15)) < RF(10) ** (-50)))
    be = [1 / ((-(u * l).log()).exp() - 1) for l in ev167 if u * l > 0]
    oc = [u * l / (1 - u * l) for l in ev167 if u * l > 0]
    print("     Bose-Einstein form on the positive modes: max |n_i - 1/(e^eps - 1)| = %s"
          % max(abs(a - b) for a, b in zip(be, oc)).str(digits=3))

print("=" * 78)
print("(H1) AT THE LEPTON LEVELS, THE MASS EQUATION'S CORRECTION IS THE TOTAL OCCUPATION")
params = {263: (QQ(144) / 13, QQ(3) / 13, [0, -1, -22, 35, 9, -85, -53, 116]),
          349: (QQ(305) / 18, QQ(33) / 46, [0, -21, -34, -49, 89, -103, -116, 86])}
rows = []
for p in [263, 349]:
    b, c, digits = params[p]
    B = matrix(QQ, BrandtModule(p).hecke_matrix(2))
    H = B.nrows()
    cp = B.charpoly()
    dcp = cp.derivative()
    delta = sum(QQ(digits[k]) / 240 ** (k + 1) for k in range(8))
    n = RF(b)
    for _ in range(200):
        x = phi ** n
        nxt = RF(b + delta) + RF(c) * (x * dcp(x) / cp(x) - H)
        if abs(nxt - n) < RF(2) ** (-190):
            n = nxt
            break
        n = nxt
    x = phi ** n
    u = 1 / x
    ev = sorted([RF(l) for l, m in cp.roots(AA) for _ in range(m)])
    Zp = sum(1 / (1 - u * l) for l in ev)
    occ = [u * l / (1 - u * l) for l in ev]
    tot = sum(occ)
    pos = [o for o in occ if o > 0]
    neg = [o for o in occ if o < 0]
    print("  level %d : n* = %s   x = %s   u = 1/x = %s" % (p, n.str(digits=17), x.str(digits=17), u.str(digits=17)))
    print("    Z_p(x) - H = %s ;  sum_a n_a = %s ;  difference = %s"
          % ((Zp - H).str(digits=20), tot.str(digits=20), (Zp - H - tot).str(digits=3)))
    print("    n* - b - delta = c (Z_p - H) : %s = %s   equal: %s"
          % ((n - RF(b + delta)).str(digits=18), (RF(c) * tot).str(digits=18),
             abs((n - RF(b + delta)) - RF(c) * tot) < RF(10) ** (-50)))
    print("    occupations: %d positive (sum %s), %d negative (sum %s) ; photon mode n_gamma = 3u/(1-3u) = %s"
          % (len(pos), sum(pos).str(digits=12), len(neg), sum(neg).str(digits=12), (3 * u / (1 - 3 * u)).str(digits=14)))
    rows.append(dict(level=int(p), n_star=n.str(digits=25), x=x.str(digits=25), u=u.str(digits=25),
                     Zp_minus_H=(Zp - H).str(digits=25), sum_occ=tot.str(digits=25),
                     photon_occ=(3 * u / (1 - 3 * u)).str(digits=25)))
rec["levels"] = rows

print("=" * 78)
print("(H3) THE DIVERGENCE AT u = 1/3 IS THE WARD FACTOR")
print("  the photon mode lambda = 3 contributes 1/(1 - 3u) to Z_p ; its occupation is 3u/(1-3u)")
print("  1 - 3u = 0 at u = 1/3, i.e. x = 3 = q + 1 = the Perron eigenvalue and the graph degree")
print("  the Ollivier curvature quantum of a (q+1)-regular graph is 1/(q+1) = the same 1/3 (section 4.6.6)")
for uu in [RF(1) / 3 - RF(10) ** (-3), RF(1) / 3 - RF(10) ** (-6)]:
    print("    u = 1/3 - %-10s : 1 - 3u = %-16s photon occupation = %s"
          % ((RF(1) / 3 - uu).str(digits=2), (1 - 3 * uu).str(digits=10), (3 * uu / (1 - 3 * uu)).str(digits=12)))

print("=" * 78)
print("(H4) WHERE THE LEVELS SIT ON THE u AXIS")
alpha = 1 / RF(137.035999084)
print("  u = 1/3 (photon, Ward zero, curvature quantum) = %s" % (RF(1) / 3).str(digits=14))
print("  u = alpha = %s   (section 4.6.5's physical off-resonance coupling)" % alpha.str(digits=14))
print("  u = 1/x at the muon = %s ; at the tau = %s" % (rows[0]["u"][:16], rows[1]["u"][:16]))
print("  ordering: u_tau < u_muon < alpha < 1/3")
json.dump(rec, open(os.path.join(OUT, "67_mode_gas_occupation_is_the_lepton_correction.json"), "w"), indent=1)
print("=" * 78)
print("written: _out/67_mode_gas_occupation_is_the_lepton_correction.json")
