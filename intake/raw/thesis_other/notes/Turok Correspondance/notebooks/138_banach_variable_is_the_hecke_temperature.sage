# 138_banach_variable_is_the_hecke_temperature.sage (2026-09-06)
# The change of variable of LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md, u = t/(1+2t^2), x = 1/u = 1/t + 2t,
# with t = 2^{-s}: x = 2^s + 2^{1-s}. Computes s for the photon (x = 3), the electron anchor (x = 1),
# the muon and tau roots n* of the note, and checks the identities used. Output: _out/138_*.txt/json.
import json, os
RF = RealField(200); CF = ComplexField(200)
phi = (1 + RF(5).sqrt())/2
lines = []
def P(s=""):
    print(s); lines.append(str(s))

# symbolic identities
S.<t, a, s> = PolynomialRing(QQ); K = S.fraction_field(); t, a = K(t), K(a)
u = t/(1 + 2*t^2); x = 1/u
P("x = 1/u = %s" % x)
r = sqrt(2)*t  # HY: r = q^{-beta}; charged pair factor (1 - r e^{i th})(1 - r e^{-i th}) = 1 - 2 r cos th + r^2
# occupation of the charged pair: sum_{+/-} r e^{+/- i th}/(1 - r e^{+/- i th}) = (2 r cos th - 2 r^2)/(1 - 2 r cos th + r^2)
# with 2 sqrt2 cos th = a (Brandt eigenvalue): 2 r cos th = a t, 2 r^2 = 4 t^2
D = 1 - a*t + 2*t^2
N_note = (a*t - 4*t^2)/D
occ = (a*t - 4*t^2)/D
P("HY charged-pair occupation (2 r cos th - 2 r^2)/(1 - 2 r cos th + r^2) with r = sqrt2 t, 2 sqrt2 cos th = a: %s ; equals the note's N_a: %s" % (occ, occ == N_note))
P("Z_p - H summand a/(x - a) = a u/(1 - a u) = %s" % (a*u/(1 - a*u)))

# t = 2^{-s}: x(s) = 2^s + 2^{1-s}
def x_of_s(sv):
    return CF(2)**sv + CF(2)**(1 - sv)
P()
P("x(s) = 2^s + 2^{1-s}: x(s) - x(1-s) at s = 0.3 + 0.7i: %s" % abs(x_of_s(CF(0.3, 0.7)) - x_of_s(1 - CF(0.3, 0.7))))
P("x(1/2) = 2 sqrt2 = %.15f (Deligne edge); x(1) = 3 = Perron/Eisenstein eigenvalue" % RF(x_of_s(CF(1)/2).real()))

rows = []
def s_real(xv):     # real s >= 1/2 with 2^s + 2^{1-s} = xv, xv >= 2 sqrt2
    # 2^s = (xv + sqrt(xv^2 - 8))/2
    return ((xv + (xv^2 - 8).sqrt())/2).log()/RF(2).log()
def s_line(xv):     # s = 1/2 + i tau with 2 sqrt2 cos(tau log 2) = xv, |xv| <= 2 sqrt2
    return (xv/(2*RF(2).sqrt())).arccos()/RF(2).log()

n_mu = RF("11.07952565046654"); n_tau = RF("16.94470160162334")   # roots from the note (220-bit run)
for name, n in [("photon (x = 3)", None), ("electron anchor (x = 1)", RF(0)), ("muon", n_mu), ("tau", n_tau)]:
    xv = RF(3) if n is None else phi**n
    if xv >= 2*RF(2).sqrt():
        sv = s_real(xv); beta = sv - RF(1)/2
        P("  %-26s x = %.10f  s = %.12f (real axis)  beta = s - 1/2 = %.12f  2^{1-s} = %.3e" % (name, xv, sv, beta, RF(2)**(1 - sv)))
        rows.append({"name": name, "x": float(xv), "s_re": float(sv), "s_im": float(0)})
    else:
        tau = s_line(xv)
        P("  %-26s x = %.10f  s = 1/2 + i tau, tau = %.12f (critical line; cos(tau log 2) = x/(2 sqrt2), cos^2 = %.6f)" % (name, xv, tau, (xv/(2*RF(2).sqrt()))**2))
        rows.append({"name": name, "x": float(xv), "s_re": float(0.5), "s_im": float(tau)})
P("  n log(phi)/log(2) for muon, tau: %.12f  %.12f  (= s + log2(1 + 2^{1-2s}))" % (n_mu*phi.log()/RF(2).log(), n_tau*phi.log()/RF(2).log()))
P("  s_tau - s_mu = %.12f ; s_mu - 1 = %.12f" % (rows[3]["s_re"] - rows[2]["s_re"], rows[2]["s_re"] - 1))

os.makedirs("_out", exist_ok=True)
open("_out/138_banach_variable_is_the_hecke_temperature.txt", "w").write("\n".join(lines) + "\n")
json.dump({"rows": rows}, open("_out/138_banach_variable_is_the_hecke_temperature.json", "w"), indent=1)
