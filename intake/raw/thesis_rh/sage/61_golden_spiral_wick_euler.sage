"""
61_golden_spiral_wick_euler.sage  -- DATA ONLY (no conclusions baked)
The simple identity (Tom, 2026-07-01): the fold (x phi) and the Wick (x i = e^{i pi/2}) are not
two operations -- they are ONE quarter-turn of the GOLDEN SPIRAL, generator G = phi * i.
We keep treating the spiral as a circle; making time complex (the Wick) is the rotation, the golden
fold is the growth, and Euler ties them.

  G = phi * i = phi * e^{i pi/2}          quarter-turn: fold (|G|=phi) + Wick (arg = pi/2)
  G^2 = -phi^2                             half-turn = CPT (e^{i pi} = -1) x shell ratio phi^2
  G^4 = phi^4                              full turn (e^{2 pi i}=1) = sigma_1 = 4 golden folds
so ONE full turn of the golden spiral = 4 folds (sigma_1), the half-turn is the CPT/shell-ratio phi^2,
and the quarter-turn is the Wick. The golden ANGLE 2pi/phi^2 = 137.508 deg ~ alpha^{-1} (the inter-
shell step, 4.3.2) is the spiral's turn. The primes/zeros are literally spirals: p^s = sqrt(p) e^{i g log p}
on Re(s)=1/2 -- RH = every zero-spiral has the SAME growth exponent 1/2 (the marginal/extremal circle).
DATE: 2026-07-01
"""
from sage.all import *
import numpy as np

K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1 + r5)/2
CF = ComplexField(60); I = CF.gen()
checks = {}

# ---------- the golden-spiral generator G = phi * i ----------
G = CF(phi) * I
checks['|G|=phi_(fold)'] = bool(abs(abs(G) - CF(phi)) < 1e-40)
checks['arg(G)=pi/2_(Wick)'] = bool(abs(G.arg() - CF.pi()/2) < 1e-40)
# half-turn = CPT (e^{i pi} = -1) x shell ratio phi^2
G2 = G*G
checks['G^2 = -phi^2 (CPT x shell ratio)'] = bool(abs(G2 - CF(-phi**2)) < 1e-14)
# full turn = sigma_1 = 4 folds
G4 = G2*G2
checks['G^4 = phi^4 (full turn = sigma_1=4 folds)'] = bool(abs(G4 - CF(phi**4)) < 1e-12)
# Euler backbone
checks['euler_e^{i pi}=-1'] = bool(abs((I*CF.pi()).exp() + 1) < 1e-14)
checks['euler_e^{2 pi i}=1'] = bool(abs((2*I*CF.pi()).exp() - 1) < 1e-14)

print("golden-spiral generator G = phi*i = phi*e^{i pi/2}:")
print("  |G| = %.6f = phi   (the fold, radial growth)" % float(abs(G)))
print("  arg(G) = %.6f = pi/2  (the Wick, imaginary-time rotation)" % float(G.arg()))
print("  G^2 = %s  = -phi^2 = %.6f   (half-turn: CPT x shell ratio phi^2)" % (str(G2)[:22], float(-phi**2)))
print("  G^4 = %s  = phi^4  = %.6f   (full turn = sigma_1 = 4 folds)" % (str(G4)[:22], float(phi**4)))

# ---------- the golden angle = the spiral's turn ~ alpha^{-1} ----------
golden_angle_deg = 360.0 / float(phi**2)
checks['golden_angle_2pi/phi^2=137.508deg'] = bool(abs(golden_angle_deg - 137.508) < 0.01)
print("\ngolden angle (spiral turn) = 360/phi^2 = %.3f deg  ~ alpha^{-1} (137.036) + 0.47 (4.3.2)" % golden_angle_deg)

# ---------- the primes/zeros ARE spirals: p^s = sqrt(p) e^{i gamma log p} on the line ----------
from mpmath import zetazero
g1 = float(zetazero(1).imag)                                  # first zero height
print("\nprimes as spirals on Re(s)=1/2 (p^s = sqrt(p) * e^{i gamma log p}), gamma_1 = %.4f:" % g1)
print("  p    |p^s|=sqrt(p)   arg=gamma_1*log p (mod 2pi, deg)")
for p in [2, 3, 5, 7, 11]:
    s = CF(0.5) + CF(g1)*I
    ps = CF(p)**s
    print("  %2d    %.4f          %.2f" % (p, float(abs(ps)), float((CF(g1)*CF(p).log()).arg_mod2pi() if hasattr(CF(0),'arg_mod2pi') else (g1*np.log(p)) % (2*np.pi))*180/np.pi))
checks['prime_spiral_growth_is_sqrt_p'] = bool(all(abs(abs(CF(p)**(CF(0.5)+CF(g1)*I)) - CF(p).sqrt()) < 1e-6 for p in [2,3,5,7,11]))

print("\nchecks:")
for c, v in checks.items():
    print("  %-40s %s" % (c, v))
print("\nREADING: fold and Wick are one quarter-turn of the golden spiral (G = phi*i). Half-turn = CPT")
print("x shell-ratio phi^2; full turn = sigma_1 = 4 folds; the spiral's angle ~ alpha^{-1}. The zeros are")
print("prime-spirals sqrt(p) e^{i gamma log p}; RH = all share the growth exponent 1/2 (the marginal circle).")
print("\nALL PASS:", all(checks.values()))

import json, os
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "61_golden_spiral_wick_euler.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "golden_angle_deg": golden_angle_deg, "all_pass": bool(all(checks.values()))},
              f, indent=2, default=str)
print("saved -> _out/61_golden_spiral_wick_euler.json")
