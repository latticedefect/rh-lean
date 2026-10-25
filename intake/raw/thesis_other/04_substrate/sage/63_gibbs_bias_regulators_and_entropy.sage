# 63_gibbs_bias_regulators_and_entropy.sage  (2026-09-06)
# The Gibbs-bias / regulator identities of Ch4 section 4.5.2d, evaluated exactly on the whole
# one-parameter family of two-state Bloch directions, and checked against Ch4's entropy numbers.
# For a Bloch polar angle theta with c = cos theta:
#   p0 = (1+c)/2, p1 = (1-c)/2, odds r = p0/p1 = cot^2(theta/2), bias = log r = 2 log cot(theta/2),
#   p0 p1 = (1-c^2)/4 = sin^2(theta)/4,  S(c) = -p0 log p0 - p1 log p1.
# Blocks:
#  (1) the exact closed form S(c) = -(1/2) log(p0 p1) - (c/2) log r ;
#  (2) the two directions Ch4 already carries: c = 1/sqrt3 ([111], section 4.1.3, 4.5.2d)
#      and c = 1/sqrt5 (the cell's golden extremality r_0/a, section 4.1.2);
#  (3) the Chebyshev/Beraha family cot(theta/2) = 2 cos(pi/n), odds = 4 cos^2(pi/n);
#  (4) the unique direction with p0 p1 = cos^2 theta ;
#  (5) the entropy comparisons: Bekenstein sigma_1 = 4 bits, the cascade fold count 15 = 1+2+4+8,
#      the Cardy entropy at one quantum 2 pi/sqrt5, the dephased entropy, log phi, log(2+sqrt3);
#  (6) integer-relation tests, acceptance |P(v)| < 1e-25 at 34 digits and max|coeff| < 1e4.
import json, os
from sage.all import *

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out")
os.makedirs(OUT, exist_ok=True)
R = RealField(200)
rec = {}
var('c')

print("=" * 78)
print("(1) THE CLOSED FORM")
p0 = (1 + c) / 2
p1 = (1 - c) / 2
S_direct = -p0 * log(p0) - p1 * log(p1)
S_closed = -log(p0 * p1) / 2 - (c / 2) * log(p0 / p1)
print("  S(c) = -(1/2) log(p0 p1) - (c/2) log(p0/p1) : identity holds symbolically: %s"
      % bool((S_direct - S_closed).simplify_full().is_trivial_zero() or (S_direct - S_closed).canonicalize_radical().is_trivial_zero()))
for cv in [R(1) / R(3).sqrt(), R(1) / R(5).sqrt(), R(1) / 2, R(1) / 3]:
    a = -((1 + cv) / 2) * ((1 + cv) / 2).log() - ((1 - cv) / 2) * ((1 - cv) / 2).log()
    b = -(((1 - cv ** 2) / 4).log()) / 2 - (cv / 2) * (((1 + cv) / (1 - cv)).log())
    print("    c = %-22s  S_direct = %-22s  S_closed = %-22s  diff = %s"
          % (cv.str(digits=12), a.str(digits=18), b.str(digits=18), (a - b).str(digits=6)))

print("=" * 78)
print("(2) THE TWO DIRECTIONS CHAPTER 4 CARRIES")
rows = []
for name, csym, label in [("[111] Bloch (magic angle)", 1 / sqrt(AA(3)), "1/sqrt3"),
                          ("golden extremality r_0/a", 1 / sqrt(AA(5)), "1/sqrt5")]:
    cA = AA(csym)
    r = (1 + cA) / (1 - cA)
    pp = (1 - cA ** 2) / 4
    sin2 = 1 - cA ** 2
    coth = sqrt((1 + cA) / (1 - cA))
    cR = R(cA)
    bias = R(r).log()
    Sv = -((1 + cR) / 2) * ((1 + cR) / 2).log() - ((1 - cR) / 2) * ((1 - cR) / 2).log()
    print("  %s   c = %s" % (name, label))
    print("    odds p0/p1 = %s   minpoly %s" % (R(r).str(digits=18), r.minpoly()))
    print("    p0 p1 = %s   sin^2 theta = %s   cos^2 theta = %s"
          % (QQ(pp) if pp in QQ else pp, QQ(sin2) if sin2 in QQ else sin2, QQ(cA ** 2) if cA ** 2 in QQ else cA ** 2))
    print("    cot(theta/2) = %s   minpoly %s" % (R(coth).str(digits=18), coth.minpoly()))
    print("    bias = log(odds) = %s   S = %s nats   theta = %s deg"
          % (bias.str(digits=18), Sv.str(digits=18), (arccos(cR) * 180 / R(pi)).str(digits=10)))
    rows.append(dict(name=name, c=label, odds=R(r).str(digits=25), odds_minpoly=str(r.minpoly()),
                     p0p1=str(pp), sin2=str(sin2), cot_half=R(coth).str(digits=25),
                     cot_half_minpoly=str(coth.minpoly()), bias=bias.str(digits=25), entropy=Sv.str(digits=25)))
rec["two_directions"] = rows
phi = (1 + AA(5).sqrt()) / 2
print("  exact identities:")
print("    [111]:  odds = 2 + sqrt3 = cot(pi/12) : %s   p0 p1 = 1/6 = 1/Z_B : %s   sin^2 = 2/3 = cos^2([111],[110]) : %s"
      % (AA((1 + 1 / sqrt(AA(3))) / (1 - 1 / sqrt(AA(3)))) == 2 + AA(3).sqrt(),
         (1 - AA(1) / 3) / 4 == QQ(1) / 6, 1 - AA(1) / 3 == QQ(2) / 3))
print("    golden: odds = phi^2 : %s   p0 p1 = 1/5 = 1/S = (r_0/a)^2 : %s   sin^2 = 4/5 = sigma_1/S = c_i/J_i : %s   cot(theta/2) = phi : %s"
      % (AA((1 + 1 / sqrt(AA(5))) / (1 - 1 / sqrt(AA(5)))) == phi ** 2,
         (1 - AA(1) / 5) / 4 == QQ(1) / 5, 1 - AA(1) / 5 == QQ(4) / 5,
         AA(sqrt((1 + 1 / sqrt(AA(5))) / (1 - 1 / sqrt(AA(5))))) == phi))
S111 = R(0)
S111 = -((1 + R(1) / R(3).sqrt()) / 2) * ((1 + R(1) / R(3).sqrt()) / 2).log() - ((1 - R(1) / R(3).sqrt()) / 2) * ((1 - R(1) / R(3).sqrt()) / 2).log()
Sgold = -((1 + R(1) / R(5).sqrt()) / 2) * ((1 + R(1) / R(5).sqrt()) / 2).log() - ((1 - R(1) / R(5).sqrt()) / 2) * ((1 - R(1) / R(5).sqrt()) / 2).log()
lhs111 = R(6).log() / 2 - (R(2) + R(3).sqrt()).log() / (2 * R(3).sqrt())
lhsgold = R(5).log() / 2 - ((1 + R(5).sqrt()) / 2).log() / R(5).sqrt()
print("    S_[111]  = (1/2) log Z_B - (1/(2 sqrt n_c)) Reg(Q(sqrt3)) : %s vs %s  diff %s"
      % (S111.str(digits=20), lhs111.str(digits=20), (S111 - lhs111).str(digits=6)))
print("    S_golden = (1/2) log S   - (1/sqrt S) Reg(Q(sqrt5))       : %s vs %s  diff %s"
      % (Sgold.str(digits=20), lhsgold.str(digits=20), (Sgold - lhsgold).str(digits=6)))
rec["entropy_closed_forms"] = dict(S_111=S111.str(digits=30), S_111_formula=lhs111.str(digits=30),
                                   S_golden=Sgold.str(digits=30), S_golden_formula=lhsgold.str(digits=30))

print("=" * 78)
print("(3) THE CHEBYSHEV / BERAHA FAMILY  cot(theta/2) = 2 cos(pi/n),  odds = 4 cos^2(pi/n) = 2 + 2 cos(2 pi/n)")
print("  n    2cos(pi/n)         odds B_n            cos theta            bias = 2 log 2cos(pi/n)   framework")
tab3 = []
notes = {3: "", 4: "tetrahedral angle cos = 1/3", 5: "S : golden extremality, bias = height rung 2 log phi",
         6: "Z_B", 10: "", 12: "Z_A : the [111] Gibbs bias, Reg Q(sqrt3)"}
for n in [3, 4, 5, 6, 8, 10, 12]:
    lam = 2 * cos(AA(pi) / n) if False else AA(2 * cos(pi / n))
    Bn = lam ** 2
    ct = (Bn - 1) / (Bn + 1)
    print("  %-4d %-18s %-19s %-20s %-24s %s"
          % (n, R(lam).str(digits=14), R(Bn).str(digits=15), R(ct).str(digits=16), R(Bn).log().str(digits=16), notes.get(n, "")))
    tab3.append(dict(n=int(n), two_cos=R(lam).str(digits=20), odds=R(Bn).str(digits=20),
                     cos_theta=R(ct).str(digits=20), bias=R(Bn).log().str(digits=20)))
rec["beraha"] = tab3

print("=" * 78)
print("(4) THE UNIQUE DIRECTION WITH p0 p1 = cos^2 theta")
sols = solve((1 - c ** 2) / 4 == c ** 2, c)
print("  (1-c^2)/4 = c^2  solutions: %s   i.e. c = 1/sqrt5 = r_0/a (the cell's extremality)" % sols)
print("  there p0 p1 = 1/5 = (r_0/a)^2 and sin^2 theta = 4/5 = the Kerr/CFT charge per spin c_i/J_i and the surgery yield 12/15")

print("=" * 78)
print("(5) THE ENTROPY NUMBERS OF CHAPTER 4")
vals = {"S_[111] dephased (4.5.2d)": S111,
        "S_golden (this receipt)": Sgold,
        "Reg Q(sqrt3) = log(2+sqrt3)": (R(2) + R(3).sqrt()).log(),
        "Reg Q(sqrt5) = log phi": ((1 + R(5).sqrt()) / 2).log(),
        "height rung 2 log phi": 2 * ((1 + R(5).sqrt()) / 2).log(),
        "Bekenstein sigma_1 bits = log 16": R(16).log(),
        "one fold bit = log 2": R(2).log(),
        "cascade folds log 15": R(15).log(),
        "Cardy S_BH(J=1) = 2 pi/sqrt5": 2 * R(pi) / R(5).sqrt(),
        "sigma_1 log 2 (4 bits)": 4 * R(2).log(),
        "kappa* (Theorem H)": R("-0.217613107814716235233196101520432217246489979")}
for k, v in vals.items():
    print("  %-30s %s" % (k, v.str(digits=18)))
print("  ratios:")
pairs = [("S_[111]/log phi", S111 / ((1 + R(5).sqrt()) / 2).log()),
         ("S_[111]/Reg Q(sqrt3)", S111 / (R(2) + R(3).sqrt()).log()),
         ("S_[111]/log 2", S111 / R(2).log()),
         ("S_golden/log phi", Sgold / ((1 + R(5).sqrt()) / 2).log()),
         ("S_golden/S_[111]", Sgold / S111),
         ("Cardy/(sigma_1 log 2)", (2 * R(pi) / R(5).sqrt()) / (4 * R(2).log())),
         ("Cardy/S_[111]", (2 * R(pi) / R(5).sqrt()) / S111)]
for k, v in pairs:
    print("    %-24s %s" % (k, v.str(digits=18)))

print("=" * 78)
print("(6) INTEGER-RELATION TESTS")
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
rel = [algdep_report("S_[111]", S111), algdep_report("S_golden", Sgold),
       algdep_report("S_[111]/log 2", S111 / R(2).log()),
       algdep_report("S_golden/log phi", Sgold / ((1 + R(5).sqrt()) / 2).log()),
       algdep_report("exp(S_[111])", S111.exp()), algdep_report("exp(S_golden)", Sgold.exp()),
       algdep_report("Cardy/(4 log 2)", (2 * R(pi) / R(5).sqrt()) / (4 * R(2).log())),
       algdep_report("Cardy/S_[111]", (2 * R(pi) / R(5).sqrt()) / S111)]
rec["relations"] = rel
json.dump(rec, open(os.path.join(OUT, "63_gibbs_bias_regulators_and_entropy.json"), "w"), indent=1)
print("=" * 78)
print("written: _out/63_gibbs_bias_regulators_and_entropy.json")
