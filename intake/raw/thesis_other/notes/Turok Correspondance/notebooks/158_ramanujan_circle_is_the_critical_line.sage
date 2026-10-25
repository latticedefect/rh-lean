# Turok notebook 158 (2026-09-07) — copy of thesis receipt `13_engagements_open_conclusions/sage/02_ramanujan_circle_is_the_critical_line.sage`; outputs in _out/ under this notebook's name.
#!/usr/bin/env sage
"""
02 — the 30 Bass roots at 167, the Ramanujan circle, and the Satake angles.
Date: 2026-09-07.

Extends: 14_number_theory/rh_proof/scripts/05_ihara_roots.sage (root radii at ten primes,
float),
10_sm_lagrangian/sage/13_ihara_variable_is_the_fugacity.sage (28/30 at 167, the z-image),
07_mass_spectrum/sage/86 (theta_a = tau_a log 2).

Computes
(1) exact: every cuspidal eigenvalue of B_2(p) has lambda^2 - 8 < 0, so both roots of
    1 - lambda u + 2u^2 have |u|^2 = 1/2 exactly; the Eisenstein lambda = 3 gives u = 1, 1/2.
(2) the 14 tau values at 167 with s = 1/2 + i tau, against theta_a / log 2.
(3) the same count at 167, 197, 263, 349.
(4) the image of |u| = 1/sqrt(2) under z = 1/u + 2u.
"""
from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s); LINES.append(str(s))

R = PolynomialRing(QQ, 'u'); u = R.gen()
T = PolynomialRing(QQ, 'T').gen()
RF = RealField(200)
CF = ComplexField(200)
rec = {}

P("=" * 78)
P("02  THE RAMANUJAN CIRCLE OF THE IHARA ZETA IS THE CRITICAL LINE")
P("=" * 78)

# -------------------------------------------------------------------- (1)(3)
rec["levels"] = {}
P()
P("(1)(3) exact radii: lambda^2 < 8 for every cuspidal eigenvalue  =>  |u|^2 = 1/2 exactly")
P("   p    H   deg pencil   cuspidal   on |u|=1/sqrt2 (exact)   off-circle roots   max lambda^2/8")
P("   " + "-" * 92)
for p in [167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()
    cp = B.charpoly('T')
    quo = cp.quo_rem(T - 3)[0]
    lams = quo.roots(AA, multiplicities=True)
    n_cusp = sum(m for _, m in lams)
    on_circle = 0
    worst = AA(0)
    for lam, m in lams:
        disc = lam**2 - 8
        assert disc < 0
        on_circle += 2 * m
        worst = max(worst, lam**2 / 8)
    P("  %3d  %3d      %3d        %3d           %3d                  %s              %.15f"
      % (p, H, 2 * H, n_cusp, on_circle, "u = 1, 1/2", float(worst)))
    rec["levels"][str(p)] = {"H": int(H), "pencil_degree": int(2 * H),
                             "cuspidal": int(n_cusp), "on_circle_exact": int(on_circle),
                             "off_circle": ["u=1", "u=1/2"],
                             "max_lambda_sq_over_8": float(worst)}

# -------------------------------------------------------------------- (2)
P()
P("(2) at 167: the fourteen tau with s = 1/2 + i tau, and theta_a = tau_a log 2")
B = BrandtModule(167).hecke_matrix(2)
quo = B.charpoly('T').quo_rem(T - 3)[0]
lams = sorted([RF(r) for r in quo.roots(AA, multiplicities=False)])
mult = {}
for r, m in quo.roots(AA, multiplicities=True):
    mult[RF(r)] = m
log2 = RF(2).log()
rows = []
P("     a    lambda_a              theta_a = arccos(l/2sqrt2)   tau_a = theta_a/log2   |u|")
P("   " + "-" * 88)
for i, lam in enumerate(lams):
    th = (lam / (2 * RF(2).sqrt())).arccos()
    tau = th / log2
    uu = CF(2)**(-CF(RF(0.5), tau))
    rows.append({"lambda": str(lam), "theta": str(th), "tau": str(tau), "abs_u": float(abs(uu))})
    P("   %3d   %+.15f      %.15f            %.15f     %.15f"
      % (i, float(lam), float(th), float(tau), float(abs(uu))))
rec["tau_table_167"] = rows
gold = [(-1 + RF(5).sqrt()) / 2, -(1 + RF(5).sqrt()) / 2]
P()
P("   the two golden eigenvalues 1/phi, -phi sit at tau = %.12f, %.12f  (theta_2 = %.12f, %.12f)"
  % (float((gold[0] / (2 * RF(2).sqrt())).arccos() / log2),
     float((gold[1] / (2 * RF(2).sqrt())).arccos() / log2),
     float((gold[0] / (2 * RF(2).sqrt())).arccos()),
     float((gold[1] / (2 * RF(2).sqrt())).arccos())))
rec["golden_tau"] = [float((g / (2 * RF(2).sqrt())).arccos() / log2) for g in gold]
rec["golden_theta"] = [float((g / (2 * RF(2).sqrt())).arccos()) for g in gold]

# -------------------------------------------------------------------- (4)
P()
P("(4) the image of |u| = 1/sqrt2 under z = 1/u + 2u is the real segment [-2sqrt2, 2sqrt2]")
half = 1 / RF(2).sqrt()
for k in range(5):
    ang = RF(k) * RF.pi() / 8
    uu = CF(half * ang.cos(), half * ang.sin())
    z = 1 / uu + 2 * uu
    P("   u = %+.9f%+.9fi   ->   z = %+.15f  (Im %.2e)"
      % (float(uu.real()), float(uu.imag()), float(z.real()), float(abs(z.imag()))))
rec["z_image_real"] = True

# -------------------------------------------------------------------- (5)
P()
P("(5) numeric root radii of det(I - uB + 2u^2 I) at 167, for the record")
I = identity_matrix(ZZ, B.nrows())
pen = (I - u * B + 2 * u**2 * I).det()
rts = pen.roots(ComplexField(100), multiplicities=True)
tot = sum(m for _, m in rts)
onc = sum(m for r, m in rts if abs(abs(r) - 1 / RF(2).sqrt()) < RF(10)**(-25))
P("   total roots %d   on |u| = 1/sqrt2 to 1e-25 : %d   others: %s"
  % (tot, onc, sorted(set(str(RealField(30))[:0] or "%.6f" % float(abs(r))
                          for r, m in rts if abs(abs(r) - 1 / RF(2).sqrt()) >= RF(10)**(-25)))))
rec["numeric_167"] = {"total": int(tot), "on_circle": int(onc)}

with open(os.path.join(OUT, "158_ramanujan_circle_is_the_critical_line.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "158_ramanujan_circle_is_the_critical_line.json"), "w") as fh:
    json.dump(rec, fh, indent=2)
P()
P("written: _out/158_ramanujan_circle_is_the_critical_line.{txt,json}")
