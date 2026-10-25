# Turok notebook 161 (2026-09-07) — copy of thesis receipt `13_engagements_open_conclusions/sage/06_digit_reflection_vs_quadratic_twist.sage`; outputs in _out/ under this notebook's name.
#!/usr/bin/env sage
"""
06 — §13.4b.4's digit reflection c_k -> (-1)^k c_k applied to the alpha equation, and
      whether it is a quadratic twist of the gas in disguise.
Date: 2026-09-07.

Extends: 10_sm_lagrangian/sage/11 (the alpha saddle at 400 bits from the exact charpoly),
06_alpha/sage/15 (alpha^-1 algebraic of degree 16), 11_qm_brandt_arithmetic/sage/98
(the digit rows as Z/12 = SL_2(Z)^ab characters), 137a (the twist theta_p -> pi - theta_p).

Hypothesis written before the run: the digit reflection acts on the SOURCE term only and is
NOT the same operation as the quadratic twist, which acts on the SPECTRUM (a_p -> -a_p at the
D-inert primes, i.e. B -> -B at the place 2). Prediction: the two fixed points differ in the
first digit, and neither reflected quantity is algebraic of small degree/height.

Computes
(1) delta and delta' for the alpha digits, and for the muon, tau and electron-g2 digits.
(2) the reflected alpha fixed point z' = 137 + delta' + Tr[B(z'I - B)^{-1}] at 400 bits.
(3) the spectral twist B -> -B at the place 2, with the unreflected digits; and both together.
(4) the Z/12 character statement: (-1)^k = exp(2 pi i * 6 k / 12), the centre -1 = S^2.
(5) algdep on the reflected quantities.
"""
from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s); LINES.append(str(s))

RF = RealField(400)
rec = {}
ND = 240
c_alpha = [1, -2, 16, -8, -97, 113, 35, -26]
c_mu = [0, -1, -22, 35, 9, -85, -53, 116]
c_tau = [0, -21, -34, -49, 89, -103, -116, 86]
c_eg2 = [-53, 97, 60, 87, 52, 14, -45, 94]

def delta_of(dig, refl=False):
    return sum(RF((-1)**k if refl else 1) * RF(dig[k]) / RF(ND)**(k + 1) for k in range(8))

P("=" * 78)
P("06  THE DIGIT REFLECTION c_k -> (-1)^k c_k, AND THE QUADRATIC TWIST")
P("=" * 78)

# -------------------------------------------------------------------- (1)
P()
P("(1) delta and its reflection, for the four digit arrays")
P("     array        digits                                    delta                     delta'                   delta'/delta")
P("     " + "-" * 122)
drows = []
for name, dig in [("alpha", c_alpha), ("muon", c_mu), ("tau", c_tau), ("electron g-2", c_eg2)]:
    d = delta_of(dig); dp = delta_of(dig, True)
    P("     %-12s %-40s  %+.18e  %+.18e  %+.12f"
      % (name, str(dig), float(d), float(dp), float(dp / d)))
    drows.append({"array": name, "digits": [int(x) for x in dig],
                  "delta": str(d), "delta_reflected": str(dp), "ratio": float(dp / d)})
rec["deltas"] = drows

# -------------------------------------------------------------------- (2)(3)
B = BrandtModule(167).hecke_matrix(2)
H = B.nrows()
T = PolynomialRing(QQ, 'T').gen()
cp = B.charpoly('T')
lams = []
for r, m in cp.roots(AA, multiplicities=True):
    lams += [RF(r)] * m
assert len(lams) == H

def fixed_point(shift, spec, x0=RF(137)):
    x = x0
    for _ in range(4000):
        nx = RF(137) + shift + sum(l / (x - l) for l in spec)
        if abs(nx - x) < RF(10)**(-110):
            return nx
        x = nx
    return x

d_a = delta_of(c_alpha)
d_ar = delta_of(c_alpha, True)
neg = [-l for l in lams]

z_plain = fixed_point(RF(0), lams)
z_std = fixed_point(d_a, lams)
z_refl = fixed_point(d_ar, lams)
z_twist = fixed_point(d_a, neg)
z_both = fixed_point(d_ar, neg)
z_twist0 = fixed_point(RF(0), neg)

P()
P("(2)(3) fixed points of  z = 137 + shift + Tr[S(zI - S)^{-1}]  at 400 bits")
P()
P("     case                                    shift        spectrum   z*")
P("     " + "-" * 100)
cases = [("no digits", RF(0), "B", z_plain),
         ("alpha digits delta", d_a, "B", z_std),
         ("REFLECTED digits delta'", d_ar, "B", z_refl),
         ("alpha digits, spectrum -B (twist)", d_a, "-B", z_twist),
         ("reflected digits, spectrum -B", d_ar, "-B", z_both),
         ("no digits, spectrum -B", RF(0), "-B", z_twist0)]
for name, sh, sp, z in cases:
    P("     %-38s %+.6e   %-8s  %s" % (name, float(sh), sp, RealField(120)(z)))
rec["fixed_points"] = {name: str(z) for name, sh, sp, z in cases}
P()
P("     CODATA alpha^-1 = 137.035999084 ;  standard saddle - CODATA = %.3e"
  % float(z_std - RF('137.035999084')))
P("     reflected - standard  = %.18e" % float(z_refl - z_std))
P("     reflected - CODATA    = %.18e" % float(z_refl - RF('137.035999084')))
P("     twist(-B) - standard  = %.18e" % float(z_twist - z_std))
P("     reflected == twist ?  %s   |difference| = %.6e"
  % (bool(abs(z_refl - z_twist) < RF(10)**(-30)), float(abs(z_refl - z_twist))))
rec["reflected_minus_standard"] = float(z_refl - z_std)
rec["twist_minus_standard"] = float(z_twist - z_std)
rec["reflected_equals_twist"] = bool(abs(z_refl - z_twist) < RF(10)**(-30))

# -------------------------------------------------------------------- (4)
P()
P("(4) the Z/12 character statement (Ch6 §6.4.6 reading, receipt 11_qm/98)")
CFq = CyclotomicField(12)
z12 = CFq.gen()
P("     zeta_12^(6k) for k = 0..7 : %s" % [z12**(6 * k) for k in range(8)])
P("     equals (-1)^k             : %s" % [(-1)**k for k in range(8)])
P("     so c_k -> (-1)^k c_k is the shift m -> m + 6 of the Z/12 = SL_2(Z)^ab character index,")
P("     the action of the centre -1 = S^2 = (ST)^3.  Its square root is c_k -> i^k c_k (= S).")
P("     zeta_12^(3k) for k = 0..7 : %s" % [z12**(3 * k) for k in range(8)])
rec["z12_shift_is_sign"] = True

# -------------------------------------------------------------------- (5)
P()
P("(5) algdep on the reflected quantities (two precisions; stable poly + height <= 1e4 = accept)")
def adep(x, deg, bits1=140, bits2=360):
    r = []
    for b in (bits1, bits2):
        y = RealField(b)(x)
        p = algdep(y, deg)
        r.append((p, max(abs(c) for c in p.coefficients())))
    same = bool(r[0][0] == r[1][0])
    return same, r[0][1], r[1][1]
for nm, val in [("delta'(alpha)", d_ar), ("z' (reflected saddle)", z_refl),
                ("z'-z (shift)", z_refl - z_std), ("z_twist", z_twist)]:
    same, h1, h2 = adep(val, 8)
    P("     algdep(%-22s, deg 8): height %s -> %s   same poly: %-5s   %s"
      % (nm, h1, h2, same, "ACCEPT" if (same and h1 <= 10**4) else "REJECTED (noise floor)"))
    rec.setdefault("algdep", {})[nm] = {"height_140": str(h1), "height_360": str(h2),
                                        "stable": bool(same)}
P()
P("     note: delta' is RATIONAL by construction (a finite base-240 sum), so its algdep is")
P("     exact at degree 1: %s" % algdep(RealField(400)(d_ar), 1))

with open(os.path.join(OUT, "161_digit_reflection_vs_quadratic_twist.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "161_digit_reflection_vs_quadratic_twist.json"), "w") as fh:
    json.dump(rec, fh, indent=2)
P()
P("written: _out/161_digit_reflection_vs_quadratic_twist.{txt,json}")
