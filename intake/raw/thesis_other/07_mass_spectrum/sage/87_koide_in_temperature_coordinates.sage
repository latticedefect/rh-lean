# 87_koide_in_temperature_coordinates.sage (2026-09-06)
# Koide K = 2/3 (Ch7 7.3.4) rewritten in the Hecke-temperature coordinate x = 2^s + 2^{1-s} of 7.3.1c.
# Extends 07_mass_spectrum/sage/07_lepton_tower.sage (K, kappa, depths) and
# 07_mass_spectrum/sage/77_banach_variable_is_the_hecke_temperature.sage (the coordinate).
# (1) the half-place identity sqrt(q^s + q^{1-s} + 2 sqrt q) = q^{s/2} + q^{(1-s)/2}, symbolic.
# (2) K from the framework x_l and from PDG, to 30 digits.
# (3) the Deligne-shifted Koide K' on x_l + 2 sqrt 2 (the half-place ladder squared).
# (4) integer-relation searches on the three temperatures (s_e complex, s_mu, s_tau).
# (5) the Brannen angle in the temperature coordinate.
# Output: _out/87_*.txt / .json
import json, os
RF = RealField(400); CF = ComplexField(400)
lines = []
def P_(v=""):
    print(v); lines.append(str(v))

# (1) symbolic half-place identity
var('qq ss')
lhs = sqrt(qq**ss + qq**(1-ss) + 2*sqrt(qq))
rhs = qq**(ss/2) + qq**((1-ss)/2)
diff_sq = ((qq**(ss/2) + qq**((1-ss)/2))**2 - (qq**ss + qq**(1-ss) + 2*sqrt(qq))).simplify_full()
P_("(1) HALF-PLACE IDENTITY")
P_("    (q^{s/2} + q^{(1-s)/2})^2 - (q^s + q^{1-s} + 2 sqrt q) = %s" % diff_sq)
P_("    so sqrt(x_q(s) + 2 sqrt q) = x_{sqrt q}(s): the square root of the Deligne-shifted ladder")
P_("    is the same ladder at the half place sqrt q.  At q = 2: sqrt(x + 2 sqrt2) = 2^{s/2} + 2^{(1-s)/2}.")
P_("")

phi = (1 + RF(5).sqrt())/2
n_mu = RF("11.079525650466535666371049665251208843166737521840241308524599727")
n_tau = RF("16.944701601623344511232818051510142509144270060853658600838028616")
x = {"e": RF(1), "mu": phi**n_mu, "tau": phi**n_tau}
me = RF("0.51099895069")
pdg = {"e": me, "mu": RF("105.6583755"), "tau": RF("1776.86")}
edge = 2*RF(2).sqrt()

def s_of_x(xv):
    if abs(xv) <= edge:
        return CF(RF(1)/2, (xv/edge).arccos()/RF(2).log())
    return CF(((xv + (xv**2 - 8).sqrt())/2).log()/RF(2).log())

P_("(2) KOIDE FROM THE FRAMEWORK LADDER")
K_fw = sum(x.values())/(sum(v.sqrt() for v in x.values()))**2
K_pdg = sum(pdg.values())/(sum(v.sqrt() for v in pdg.values()))**2
P_("    x_e, x_mu, x_tau = %s, %s, %s" % (x["e"].str(digits=20), x["mu"].str(digits=20), x["tau"].str(digits=20)))
for k in ["e", "mu", "tau"]:
    P_("    s(%-4s) = %s" % (k, s_of_x(x[k]).str(digits=22)))
P_("    K (framework)  = %s" % K_fw.str(digits=30))
P_("    K (PDG)        = %s" % K_pdg.str(digits=30))
P_("    2/3            = %s" % (RF(2)/3).str(digits=30))
P_("    K_fw - 2/3     = %s" % (K_fw - RF(2)/3).str(digits=12))
P_("    K_pdg - 2/3    = %s" % (K_pdg - RF(2)/3).str(digits=12))
P_("")

P_("(3) DELIGNE-SHIFTED KOIDE ON x + 2 sqrt 2  (masses y^2 with y = 2^{s/2} + 2^{(1-s)/2})")
y = {}
for k in ["e", "mu", "tau"]:
    xv = x[k]; sv = s_of_x(xv)
    yv = CF(2)**(sv/2) + CF(2)**((1 - sv)/2)
    y[k] = yv
    P_("    %-4s x + 2sqrt2 = %s ; y = 2^{s/2}+2^{(1-s)/2} = %s ; |y^2 - (x + 2sqrt2)| = %.3e"
       % (k, (xv + edge).str(digits=20), yv.str(digits=20), RF(abs(yv**2 - (xv + edge)))))
Ksh = sum((x[k] + edge) for k in x)/(sum(y[k] for k in y))**2
P_("    K' = sum(x + 2sqrt2) / (sum y)^2 = %s" % Ksh.str(digits=30))
P_("    K' - 2/3 = %s" % (Ksh - RF(2)/3).str(digits=12))
P_("")

P_("(4) INTEGER-RELATION SEARCHES ON THE THREE TEMPERATURES")
s_mu = RF(s_of_x(x["mu"]).real()); s_tau = RF(s_of_x(x["tau"]).real())
tau_e = RF(s_of_x(x["e"]).imag())
P_("    s_mu = %s" % s_mu.str(digits=30))
P_("    s_tau = %s" % s_tau.str(digits=30))
P_("    tau_e (s_e = 1/2 + i tau_e) = %s" % tau_e.str(digits=30))
P_("    s_tau - s_mu = %s ; s_tau/s_mu = %s" % ((s_tau - s_mu).str(digits=25), (s_tau/s_mu).str(digits=25)))
for name, val in [("s_mu", s_mu), ("s_tau", s_tau), ("tau_e", tau_e),
                  ("s_tau - s_mu", s_tau - s_mu), ("s_tau/s_mu", s_tau/s_mu),
                  ("K_fw", K_fw), ("K' ", Ksh)]:
    for deg in [1, 2, 3, 4]:
        pol = algdep(val, deg, height_bound=10**6)
        if pol is not None and pol.degree() > 0:
            rr = [RF(z) for z in pol.roots(RF, multiplicities=False)]
            best = min([abs(val - z) for z in rr]) if rr else RF(1)
            if best < RF(10)**(-25):
                P_("    algdep(%s, %d) = %s  (residual %.2e)" % (name, deg, pol, RF(best)))
                break
    else:
        P_("    algdep(%s, deg <= 4, height <= 1e6): no relation at 1e-25" % name)
lin = gp.lindep([s_mu, s_tau, RF(1)])
P_("    lindep(s_mu, s_tau, 1) = %s" % lin)
lin2 = gp.lindep([s_mu, s_tau, tau_e, RF(1)])
P_("    lindep(s_mu, s_tau, tau_e, 1) = %s" % lin2)
P_("")

P_("(5) THE BRANNEN FORM sqrt(m_l) proportional to 1 + sqrt2 cos(delta + 2 pi k/3)")
sq = [x[k].sqrt() for k in ["e", "mu", "tau"]]
tot = sum(sq); mean = tot/3
dev = [(v/mean - 1)/RF(2).sqrt() for v in sq]
P_("    sqrt(x_l)/mean - 1, over sqrt2 (should be cos(delta + 2 pi k/3)): %s"
   % [d.str(digits=18) for d in dev])
angs = [d.arccos() for d in dev if abs(d) <= 1]
P_("    arccos values: %s" % [a.str(digits=18) for a in angs])
P_("    rho = sqrt(6K - 2) (Brannen modulation) = %s ; sqrt2 = %s"
   % ((6*K_fw - 2).sqrt().str(digits=25), RF(2).sqrt().str(digits=25)))
P_("    rho - sqrt2 = %.6e" % RF((6*K_fw - 2).sqrt() - RF(2).sqrt()))

P_("")
P_("(6) THE KOIDE-EXACT TAU DEPTH AND ITS TEMPERATURE, AGAINST THE BANACH ROOT")
def K_of(ntau):
    xs = [RF(1), phi**n_mu, phi**RF(ntau)]
    return sum(xs)/(sum(v.sqrt() for v in xs))**2
lo, hi = RF(16), RF(18)
inc = bool(K_of(hi) > K_of(lo))
for _ in range(1200):
    mid = (lo + hi)/2
    above = bool(K_of(mid) > RF(2)/3)
    if above == inc: hi = mid
    else: lo = mid
n_koide = (lo + hi)/2
P_("    n_tau (Banach root, 7.3.1c)      = %s" % n_tau.str(digits=25))
P_("    n_tau (K = 2/3 exactly)          = %s" % n_koide.str(digits=25))
P_("    difference in depth              = %s" % (n_koide - n_tau).str(digits=12))
P_("    K at the Koide depth             = %s" % K_of(n_koide).str(digits=30))
m_tau_k = me*phi**n_koide; m_tau_b = me*phi**n_tau
P_("    m_tau (Koide-exact) = %s MeV ; m_tau (Banach) = %s MeV ; PDG 1776.86 +- 0.12"
   % (m_tau_k.str(digits=12), m_tau_b.str(digits=12)))
s_k = RF(s_of_x(phi**n_koide).real()); s_b = RF(s_of_x(phi**n_tau).real())
P_("    s_tau (Koide-exact) = %s ; s_tau (Banach) = %s ; difference = %s"
   % (s_k.str(digits=22), s_b.str(digits=22), (s_k - s_b).str(digits=12)))
P_("    (Koide 1982 value quoted in 7.3.4: 1776.9688 MeV)")

os.makedirs("_out", exist_ok=True)
open("_out/87_koide_in_temperature_coordinates.txt", "w").write("\n".join(lines) + "\n")
json.dump({"x": {k: v.str(digits=30) for k, v in x.items()},
           "s": {k: s_of_x(x[k]).str(digits=30) for k in x},
           "K_framework": K_fw.str(digits=30), "K_pdg": K_pdg.str(digits=30),
           "K_deligne_shifted": Ksh.str(digits=30),
           "two_thirds": (RF(2)/3).str(digits=30)},
          open("_out/87_koide_in_temperature_coordinates.json", "w"), indent=1, default=str)
