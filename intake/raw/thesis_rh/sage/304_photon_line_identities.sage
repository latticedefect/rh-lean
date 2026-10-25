"""
304_photon_line_identities.sage  (2026-09-04)

The four identities behind the completed photon line (RH_THEORY §6, PROOF-PATH §8, ledger 2026-09-04ao), checked:
 (a) Mellin(E_2(iy) - 1)(s) = -24 (2pi)^{-s} Gamma(s) zeta(s) zeta(s-1)   at s = 3 and s = 2.5 + 4i;
 (b) eta^3 = theta_1'(0|tau)/(2 pi) at tau = i  (mpmath's jtheta uses z, not pi z: its derivative is 1/pi of the
     standard one, so the check is eta^3 = jtheta_1'(0)/2);  Delta = eta^24 = (theta_1'(0)/2pi)^8;
 (c) sum sigma_1(n) q^n = sum n q^n/(1-q^n)  (mean energy of one bosonic mode per integer frequency) at y = 0.3;
 (d) E_2(iy) = -(1/2pi) d/dy log Delta(iy)  at y = 0.7.
Numbers only.  Receipt: _out/304_photon_line_identities.{json,stdout.txt}
"""
import json, os
from mpmath import mp, mpf, mpc, exp, pi, gamma, zeta, quad, log, jtheta, nsum, inf
mp.dps = 30
def sigma1(n): return sum(d for d in range(1, n+1) if n % d == 0)
def E2m1(y): return -24*nsum(lambda n: sigma1(int(n))*exp(-2*pi*n*y), [1, inf])
out = {}
rows_a = []
for s in [mpf(3), mpc(2.5, 4.0)]:
    lhs = quad(lambda y: E2m1(y)*y**(s-1), [0, 0.1, 1, 10, inf])
    rhs = -24*(2*pi)**(-s)*gamma(s)*zeta(s)*zeta(s-1)
    rows_a.append({"s": str(s), "mellin": str(lhs), "closed_form": str(rhs), "abs_diff": float(abs(lhs-rhs)), "rel_diff": float(abs(lhs-rhs)/abs(rhs))})
    print("(a) s=%s  |Mellin(E2-1) - closed form| = %.1e  (rel %.1e)" % (s, float(abs(lhs-rhs)), float(abs(lhs-rhs)/abs(rhs))))
out["a_mellin_E2"] = rows_a
q = exp(-2*pi); prod = mpf(1)
for k in range(1, 400): prod *= (1 - q**k)
eta = q**(mpf(1)/24)*prod
qn = exp(-pi); h = mpf("1e-8")
th1p = (jtheta(1, h, qn) - jtheta(1, -h, qn))/(2*h)      # mpmath z-convention: = (1/pi) * standard theta_1'(0)
d_b = float(abs(eta**3 - th1p/2))
print("(b) tau=i: eta^3 = %s ; jtheta_1'(0)/2 = %s ; |diff| = %.1e ; eta^24 = %s ; (jtheta_1'(0)/2)^8 = %s" %
      (mp.nstr(eta**3, 15), mp.nstr(th1p/2, 15), d_b, mp.nstr(eta**24, 12), mp.nstr((th1p/2)**8, 12)))
out["b_eta3_theta1prime"] = {"eta3": str(eta**3), "jtheta1prime0_over_2": str(th1p/2), "abs_diff": d_b,
                             "eta24": str(eta**24), "theta_over_2_pow8": str((th1p/2)**8), "convention": "mpmath jtheta(z): derivative = standard/pi"}
y = mpf("0.3"); qq = exp(-2*pi*y)
lhs = nsum(lambda n: sigma1(int(n))*qq**n, [1, inf]); rhs = nsum(lambda n: n*qq**n/(1-qq**n), [1, inf])
print("(c) y=0.3: sum sigma1 q^n = %s ; sum n q^n/(1-q^n) = %s ; |diff| = %.1e" % (mp.nstr(lhs,15), mp.nstr(rhs,15), float(abs(lhs-rhs))))
out["c_sigma1_mean_energy"] = {"y": float(0.3), "lhs": str(lhs), "rhs": str(rhs), "abs_diff": float(abs(lhs-rhs))}
def logDelta(y):
    qq = exp(-2*pi*y); pr = mpf(0)
    for k in range(1, 300): pr += log(1 - qq**k)
    return -2*pi*y + 24*pr
h = mpf("1e-6"); y = mpf("0.7")
dlog = (logDelta(y+h) - logDelta(y-h))/(2*h)
d_d = float(abs(-dlog/(2*pi) - (1 + E2m1(y))))
print("(d) y=0.7: -(1/2pi) dlogDelta/dy = %s ; E2(iy) = %s ; |diff| = %.1e" % (mp.nstr(-dlog/(2*pi),12), mp.nstr(1+E2m1(y),12), d_d))
out["d_E2_dlogDelta"] = {"y": float(0.7), "lhs": str(-dlog/(2*pi)), "rhs": str(1+E2m1(y)), "abs_diff": d_d}
o = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
json.dump({"script": "304_photon_line_identities", "date": "2026-09-04", "dps": int(mp.dps), "checks": out}, open(os.path.join(o, "304_photon_line_identities.json"), "w"), indent=1)
