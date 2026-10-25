# 89_depths_in_the_temperature_coordinate.sage (2026-09-06)
# The framework depths b = 144/13 (muon) and 305/18 (tau) of Ch7 7.3.2 against the Banach roots n*
# of 7.3.1c, in the Hecke-temperature coordinate x = phi^n = 2^s + 2^{1-s}.
# Extends experiments/sage/lepton_banach_chemical_ricci.sage (the roots) and
# 07_mass_spectrum/sage/77_banach_variable_is_the_hecke_temperature.sage (the coordinate).
# Computes: n*, the split n* - b = delta + c(Z_p - H), s(b), s(n*), the gas correction s* - s(b)
# to 20+ digits and its exact closed form, and ds/dn = (log phi/log 2)(1 - 8/x^2)^{-1/2}.
# Output: _out/89_*.txt / .json
import json, os
RF = RealField(400)
lines = []
def P_(v=""):
    print(v); lines.append(str(v))

phi = (1 + RF(5).sqrt())/2
L2 = RF(2).log(); Lphi = phi.log()
RQ = PolynomialRing(QQ, 'T')
levels = {"muon": {"p": 263, "b": QQ(144)/13, "c": QQ(3)/13, "d": [0, -1, -22, 35, 9, -85, -53, 116]},
          "tau":  {"p": 349, "b": QQ(305)/18, "c": QQ(33)/46, "d": [0, -21, -34, -49, 89, -103, -116, 86]}}
me = RF("0.51099895069")
out = {}
for name in ["muon", "tau"]:
    L = levels[name]; p = L["p"]
    B = BrandtModule(p).hecke_matrix(2); H = B.nrows()
    cp = RQ(B.charpoly().list()); Pu = cp.reverse(); dPu = Pu.derivative()
    delta = sum(QQ(L["d"][k])/QQ(240)**(k+1) for k in range(8))
    b = RF(L["b"]); c = RF(L["c"]); dl = RF(delta)
    def ZmH(n):
        u = phi**(-n)
        return -u*RF(dPu(u))/RF(Pu(u))
    def Fmap(n):  return b + dl + c*ZmH(n)
    n = b
    for _ in range(400):
        nn = Fmap(n)
        if abs(nn - n) < RF(2)**(-380): n = nn; break
        n = nn
    nstar = n
    n_nodigit = b
    for _ in range(400):
        nn = b + c*ZmH(n_nodigit)
        if abs(nn - n_nodigit) < RF(2)**(-380): n_nodigit = nn; break
        n_nodigit = nn
    xb = phi**b; xs = phi**nstar; xnd = phi**n_nodigit
    def s_re(xv):  return ((xv + (xv**2 - 8).sqrt())/2).log()/L2
    sb = s_re(xb); ss = s_re(xs); snd = s_re(xnd)
    gasterm = c*ZmH(nstar)
    P_("%s  (level %d, H = %d)" % (name, p, H))
    P_("  b = %s = %s" % (L["b"], b.str(digits=30)))
    P_("  delta (digits)        = %s" % dl.str(digits=30))
    P_("  c (Z_p - H) at n*     = %s" % gasterm.str(digits=30))
    P_("  n* = b + delta + c(Z-H) = %s" % nstar.str(digits=30))
    P_("  n* - b                = %s   ( = delta + c(Z-H): %s )"
       % ((nstar - b).str(digits=25), (dl + gasterm).str(digits=25)))
    P_("  |n* - b - delta - c(Z-H)| = %.3e" % RF(abs(nstar - b - dl - gasterm)))
    P_("  mass at n*  = %s MeV ;  mass at b = %s MeV ; mass with delta = 0 = %s MeV"
       % ((me*xs).str(digits=18), (me*xb).str(digits=18), (me*xnd).str(digits=18)))
    P_("  x(b)  = %s   s(b)  = %s" % (xb.str(digits=25), sb.str(digits=30)))
    P_("  x(n*) = %s   s(n*) = %s" % (xs.str(digits=25), ss.str(digits=30)))
    P_("  gas correction s(n*) - s(b) = %s" % (ss - sb).str(digits=25))
    P_("  exact closed form log2[(x*+sqrt(x*^2-8))/(x_b+sqrt(x_b^2-8))] = %s  |diff| = %.3e"
       % ((((xs + (xs**2-8).sqrt())/(xb + (xb**2-8).sqrt())).log()/L2).str(digits=25),
          RF(abs((ss - sb) - ((xs + (xs**2-8).sqrt())/(xb + (xb**2-8).sqrt())).log()/L2))))
    naive = (nstar - b)*Lphi/L2
    P_("  naive (n* - b) log phi/log 2 = %s" % naive.str(digits=25))
    P_("  ratio (s* - s_b)/naive       = %s" % ((ss - sb)/naive).str(digits=25))
    dsdn = Lphi/L2/(1 - 8/xs**2).sqrt()
    P_("  ds/dn at n* = (log phi/log 2)(1 - 8/x^2)^{-1/2} = %s ; log phi/log 2 = %s"
       % (dsdn.str(digits=25), (Lphi/L2).str(digits=25)))
    P_("  (1 - 8/x*^2)^{-1/2} - 1 = %s" % ((1 - 8/xs**2)**(-RF(1)/2) - 1).str(digits=12))
    P_("  s(no digits) - s(b) = %s ; s(n*) - s(no digits) = %s (the digits' share)"
       % ((snd - sb).str(digits=20), (ss - snd).str(digits=20)))
    P_("  beta = s - 1/2 at n*: %s" % (ss - RF(1)/2).str(digits=25))
    P_("")
    out[name] = {"p": int(p), "H": int(H), "b": str(L["b"]), "c": str(L["c"]),
                 "delta": str(delta), "n_star": nstar.str(digits=40),
                 "gas_term_c_ZmH": gasterm.str(digits=40),
                 "s_b": sb.str(digits=40), "s_star": ss.str(digits=40),
                 "gas_correction_in_s": (ss - sb).str(digits=40),
                 "ds_dn": dsdn.str(digits=40)}

P_("THE 7.3.1c DIGIT ARRAYS AGAINST THE 7.2.7 FRUSTRATION ARRAYS  c_k = f_k + [a x (1+x)^k]_k")
Rx = PolynomialRing(ZZ, 'X'); X = Rx.gen()
fr = {"muon": {"a": -1, "k": 0, "f": [1, -1, -22, 35, 9, -85, -53, 116], "g1": -1},
      "tau":  {"a": -37, "k": 2, "f": [37, 53, 3, -49, 89, -103, -116, 86], "g1": -148}}
for name in ["muon", "tau"]:
    D = fr[name]; back = D["a"]*X*(1 + X)**D["k"]
    coeffs = [back[i] for i in range(1, 9)]
    c = [D["f"][i] + coeffs[i] for i in range(8)]
    P_("  %s: a = %d, k = %d ; a X (1+X)^k coefficients at X^1..X^8 = %s"
       % (name, D["a"], D["k"], coeffs))
    P_("    f (7.2.7)        = %s   sum = %d" % (D["f"], sum(D["f"])))
    P_("    c = f + backbone = %s   sum = %d (= g(1) = %d: %s)"
       % (c, sum(c), D["g1"], bool(sum(c) == D["g1"])))
    P_("    7.3.1c digits    = %s   equal: %s" % (levels[name]["d"], bool(c == levels[name]["d"])))
P_("")
P_("photon x = 3 -> s = 1 ; Deligne edge x = 2 sqrt2 -> s = 1/2 ; log phi/log 2 = %s"
   % (Lphi/L2).str(digits=30))
os.makedirs("_out", exist_ok=True)
open("_out/89_depths_in_the_temperature_coordinate.txt", "w").write("\n".join(lines) + "\n")
json.dump(out, open("_out/89_depths_in_the_temperature_coordinate.json", "w"), indent=1, default=str)
