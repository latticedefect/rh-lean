# Turok notebook 160 (2026-09-07) — copy of thesis receipt `13_engagements_open_conclusions/sage/05_twin_prime_equation_in_the_one_family.sage`; outputs in _out/ under this notebook's name.
#!/usr/bin/env sage
"""
05 — §13.4b's twin-prime construction placed in the one Banach family.
Date: 2026-09-07.

Extends: fresh_derivation/200_milestone1_tower/10-14 (the twin-prime spin tests and the
Banach Taylor universality), 07_mass_spectrum/sage/85 (the g-2 equation as A'(q) = 0 with
coefficient +1), 10_sm_lagrangian/sage/11 (the alpha saddle = the lepton equation at c = 1),
07_mass_spectrum/sage/77 (the fugacity/bit coordinate).

Hypothesis written before the run: §13.4b's construction is the g-2 (Class B) equation at
level 199 in the fugacity coordinate u = a with the BOSONIC sign (+1 on log det), base
alpha/2pi and inverse stiffness alpha/(288 pi) = (alpha/2pi)/144; the parity flip acts on the
digit source delta only. Predicted numbers: V1 splitting +24.2 ppm, V3 splitting +0.78 ppm.

Computes
(1) a_e at 197 with c_e; a_199 with V1, V2, V3; the ppm splittings.
(2) the equation identified: Z_p(a) - H = Tr[aB(I-aB)^{-1}] = -a dlog det(I-aB)/da, and
    a P'(a) + mu a P(a) - (144 + delta) P(a) = 0 with mu = 288 pi / alpha, mu (alpha/2pi) = 144.
(3) the family table: coordinate, base, inverse stiffness, sign of the determinant term.
(4) the fugacity depth in bits, s, of each root.
(5) the same-H condition: (197,199) H=17; (263,269) H=23; (349,347) H=29 vs 30.
"""
from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s); LINES.append(str(s))

RF = RealField(400)
alpha_inv = RF('137.035999084')
alpha = 1 / alpha_inv
pi_v = RF.pi()
ND = 240
c_e = [-53, 97, 60, 87, 52, 14, -45, 94]
rec = {}

P("=" * 78)
P("05  §13.4b's TWIN-PRIME EQUATION, PLACED IN THE ONE BANACH FAMILY")
P("=" * 78)

def spec(p):
    B = BrandtModule(p).hecke_matrix(2)
    return B, B.nrows(), [RF(r) for r in B.charpoly().roots(AA, multiplicities=False)
                          for _ in range(B.charpoly().roots(AA, multiplicities=True)[
                              [x[0] for x in B.charpoly().roots(AA, multiplicities=True)].index(r)][1])]

def eigs_with_mult(p):
    B = BrandtModule(p).hecke_matrix(2)
    out = []
    for r, m in B.charpoly().roots(AA, multiplicities=True):
        out += [RF(r)] * m
    return B, B.nrows(), out

def delta_of(dig):
    return sum(RF(dig[k]) / RF(ND)**(k + 1) for k in range(8))

def g2_root(p, dig, iters=4000):
    B, H, lams = eigs_with_mult(p)
    d = delta_of(dig)
    def Z(q): return sum(1 / (1 - q * l) for l in lams)
    a = alpha / (2 * pi_v)
    for _ in range(iters):
        na = alpha / (2 * pi_v) * (1 + (Z(a) - RF(H) + d) / RF(144))
        if abs(na - a) < RF(10)**(-200):
            return na, H, lams, d
        a = na
    return a, H, lams, d

# -------------------------------------------------------------------- (1)
P()
P("(1) the fixed points")
a_e, H197, lam197, d_e = g2_root(197, c_e)
CODATA18 = RF('0.00115965218128')
P("   a_e (197, c_e)        = %s" % RealField(90)(a_e))
P("   CODATA 2018           = %s   diff = %.3e" % (RealField(90)(CODATA18), float(a_e - CODATA18)))
variants = [("V1 identity", [c_e[k] for k in range(8)]),
            ("V2 global sign", [-c_e[k] for k in range(8)]),
            ("V3 parity (-1)^k", [(-1)**k * c_e[k] for k in range(8)])]
rows = []
P()
P("     variant at 199        digits                                    a_199              ppm vs a_e")
P("     " + "-" * 96)
for name, dig in variants:
    a199, H199, lam199, d199 = g2_root(199, dig)
    ppm = (a199 - a_e) / a_e * RF(10)**6
    P("     %-18s  %-40s  %s   %+9.4f"
      % (name, str(dig), RealField(60)(a199), float(ppm)))
    rows.append({"variant": name, "digits": [int(x) for x in dig],
                 "a_199": str(a199), "ppm_vs_a_e": float(ppm)})
rec["variants"] = rows
rec["a_e"] = str(a_e)
rec["H_197"] = int(H197)

# -------------------------------------------------------------------- (2)
P()
P("(2) the equation identified")
B197, _, lam197b = eigs_with_mult(197)
Ru = PolynomialRing(QQ, 'u'); uu = Ru.gen()
Pu = Ru((identity_matrix(ZZ, H197) - uu * B197).det())
Pd = Pu.derivative()
mu = 288 * pi_v / alpha
def ev(poly, x): return sum(RF(poly[k]) * x**k for k in range(poly.degree() + 1))
lhs = a_e * ev(Pd, a_e) + mu * a_e * ev(Pu, a_e) - (RF(144) + d_e) * ev(Pu, a_e)
Zsum = sum(1 / (1 - a_e * l) for l in lam197b)
res = sum(a_e * l / (1 - a_e * l) for l in lam197b)
P("   mu = 288 pi / alpha = %s ;  mu * (alpha/2pi) = %s  (= 144 : %s)"
  % (RealField(40)(mu), RealField(40)(mu * alpha / (2 * pi_v)),
     bool(abs(mu * alpha / (2 * pi_v) - 144) < RF(10)**(-100))))
P("   Z_p(a) - H = %s" % RealField(60)(Zsum - RF(H197)))
P("   Tr[aB(I-aB)^-1] = %s   |diff| = %.3e"
  % (RealField(60)(res), float(abs(Zsum - RF(H197) - res))))
P("   -a P'(a)/P(a) = %s   |diff| = %.3e"
  % (RealField(60)(-a_e * ev(Pd, a_e) / ev(Pu, a_e)),
     float(abs(res + a_e * ev(Pd, a_e) / ev(Pu, a_e)))))
P("   a P'(a) + mu a P(a) - (144+delta) P(a) = %.3e   (the §7.5.5 Class-B polynomial)" % float(lhs))
rec["mu"] = str(mu)
rec["classB_residual"] = float(lhs)
rec["occupation_identity_diff"] = float(abs(Zsum - RF(H197) - res))

# -------------------------------------------------------------------- (3)
P()
P("(3) THE FAMILY — one equation, four members")
P()
P("   member                level   coordinate        base b       inverse stiffness c     det term sign   c/b")
P("   " + "-" * 108)
fam = [
    ("alpha (Ch6 §6.1 / Ch10 saddle)", "167", "z = 1/u (linear)", "137", "1",
     "- (fermionic)", "1/137"),
    ("muon mass (Ch7 §7.3.1c)", "263", "n = log_phi(1/u)", "144/13", "3/13",
     "- c/log phi (Grassmann)", "1/48"),
    ("tau mass (Ch7 §7.3.1c)", "349", "n = log_phi(1/u)", "305/18", "33/46",
     "- c/log phi (Grassmann)", "297/7015"),
    ("g-2 / twin (Ch7 §7.5.5, Ch13 §13.4b)", "197,199,263,349", "u = a (fugacity)",
     "alpha/2pi", "alpha/288pi", "+ (bosonic)", "1/144"),
]
for r in fam:
    P("   %-36s %-8s %-17s %-12s %-22s %-15s %s" % r)
rec["family"] = [{"member": r[0], "level": r[1], "coordinate": r[2], "base": r[3],
                  "inverse_stiffness": r[4], "sign": r[5], "c_over_b": r[6]} for r in fam]
P()
P("   §13.4b uses the g-2 member: the fugacity coordinate, the BOSONIC sign, base alpha/2pi,")
P("   inverse stiffness alpha/(288 pi) = (alpha/2pi)/N_B6. The parity transform c_k -> (-1)^k c_k")
P("   acts on the SOURCE delta only; the coefficient, the sign and the coordinate are unchanged.")

# -------------------------------------------------------------------- (4)
P()
P("(4) the fugacity depth in bits: x = 1/a = 2^s + 2^(1-s)")
def bits(a):
    x = 1 / a
    return (x + (x**2 - 8).sqrt()).log() / RF(2).log() - 1
for name, a in [("a_e at 197", a_e)] + [(r["variant"] + " at 199", RF(r["a_199"])) for r in rows]:
    x = 1 / a
    s = bits(a)
    P("   %-24s  a = %s   x = 1/a = %s   s = %s bits"
      % (name, RealField(30)(a), RealField(30)(x), RealField(30)(s)))
rec["bits"] = {"a_e": float(bits(a_e))}

# -------------------------------------------------------------------- (5)
P()
P("(5) the same-H condition (the load-bearing one, §13.4b.3)")
P("     pair          H(p)   H(p')   same H ?   |p - p'|")
P("     " + "-" * 50)
pairs = [(197, 199), (263, 269), (263, 257), (349, 347), (167, 173)]
hrows = []
for p, q in pairs:
    Hp = BrandtModule(p).hecke_matrix(2).nrows()
    Hq = BrandtModule(q).hecke_matrix(2).nrows()
    P("     (%3d, %3d)     %3d    %3d      %-5s      %d" % (p, q, Hp, Hq, Hp == Hq, abs(p - q)))
    hrows.append({"p": int(p), "q": int(q), "H_p": int(Hp), "H_q": int(Hq),
                  "same_H": bool(Hp == Hq)})
rec["same_H"] = hrows

# walk-count differences at the electron twin
s197 = [int((BrandtModule(197).hecke_matrix(2)**k).trace()) for k in range(1, 9)]
s199 = [int((BrandtModule(199).hecke_matrix(2)**k).trace()) for k in range(1, 9)]
dsig = [b - a for a, b in zip(s197, s199)]
P()
P("   sigma_k(197) = %s" % s197)
P("   sigma_k(199) = %s" % s199)
P("   Delta sigma  = %s" % dsig)
rec["sigma_197"] = s197; rec["sigma_199"] = s199; rec["delta_sigma"] = dsig

with open(os.path.join(OUT, "160_g2_equation_in_the_one_family.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "160_g2_equation_in_the_one_family.json"), "w") as fh:
    json.dump(rec, fh, indent=2)
P()
P("written: _out/160_g2_equation_in_the_one_family.{txt,json}")
