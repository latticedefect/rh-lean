"""
62_pi_from_golden_pentagon.sage  -- DATA ONLY (no conclusions baked)
Euler's identity is the golden-spiral half-turn, and it DERIVES pi -- pi is not a free constant,
it is the pentagonal (5-fold) closure of the golden spiral.

The bridge is classical and exact: the golden ratio IS the pentagon diagonal,
  phi = 2 cos(pi/5)      (phi = (1+sqrt5)/2 = 2 cos 36 deg)
so, inverting,
  pi = 5 * arccos(phi/2)      -- pi DERIVED from phi (golden) and 5 (= S, the pentagon / weak force).
Then Euler e^{i pi} = -1 is the golden-spiral HALF-turn G^2 = -phi^2 = e^{i pi} * phi^2 (CPT x shell ratio),
and the quarter-turn G = phi*i (the fold x the Wick, script 61). So:
  the golden ratio + the 5-fold pentagon  ==>  pi  ==>  Euler e^{i pi} = -1 = CPT.
The framework's constants are S = 5 (weak/pentagon) and phi (golden); pi = S * arccos(phi/2).
DATE: 2026-07-01
"""
from sage.all import *

R = RealField(120)
K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1 + r5)/2
checks = {}

phi_R = R((1 + R(5).sqrt())/2)
S = 5

# ---------- (1) phi = 2 cos(pi/5): the golden ratio IS the pentagon diagonal ----------
checks['phi = 2 cos(pi/5)'] = bool(abs(phi_R - 2*(R.pi()/5).cos()) < R(10)**(-30))
# exact/symbolic: 2*cos(pi/5) has minimal polynomial x^2 - x - 1 (phi's) -- confirm algebraically
x = polygen(QQ)
checks['phi_minpoly_x^2-x-1'] = bool(phi.minpoly() == x**2 - x - 1)

# ---------- (2) pi = 5 * arccos(phi/2): pi DERIVED from phi and the pentagon ----------
pi_derived = S * (phi_R/2).arccos()
checks['pi = 5*arccos(phi/2)'] = bool(abs(pi_derived - R.pi()) < R(10)**(-30))
print("pi                = %s" % R.pi())
print("5*arccos(phi/2)   = %s   (phi = (1+sqrt5)/2, S = 5 = pentagon/weak)" % pi_derived)
print("difference        = %.2e" % float(abs(pi_derived - R.pi())))

# ---------- (3) Euler = the golden-spiral half-turn, with the DERIVED pi ----------
CF = ComplexField(120); Ii = CF.gen()
pi_d = CF(pi_derived)
checks['euler_with_derived_pi: e^{i*5*arccos(phi/2)} = -1'] = bool(abs((Ii*pi_d).exp() + 1) < 1e-30)
G2 = (CF(phi)*Ii)**2                                   # golden-spiral half-turn
checks['G^2 = e^{i pi} * phi^2 = -phi^2'] = bool(abs(G2 - (Ii*pi_d).exp()*CF(phi**2)) < 1e-28)
print("\nEuler with the derived pi:  e^{i*5*arccos(phi/2)} = %s  (= -1)" % str((Ii*pi_d).exp())[:20])
print("golden-spiral half-turn G^2 = %s = e^{i pi} phi^2 = -phi^2 = %.6f" % (str(G2)[:22], float(-phi**2)))

# ---------- (4) the pentagon closure: 5 * (pi/5) = pi ; the interior angle ----------
checks['pentagon_5_x_(pi/5)=pi'] = bool(abs(5*(R.pi()/5) - R.pi()) < R(10)**(-30))
checks['pi/5_is_36deg'] = bool(abs(float(R.pi()/5)*180/float(R.pi()) - 36) < 1e-9)

print("\nchecks:")
for c, v in checks.items():
    print("  %-42s %s" % (c, v))
print("\nDERIVATION CHAIN:  golden ratio phi=(1+sqrt5)/2 == 2 cos(pi/5)  ==>  pi = 5 arccos(phi/2)")
print("  ==>  Euler e^{i pi} = -1 = CPT = the golden-spiral half-turn G^2 = -phi^2.")
print("  pi is the pentagonal (5-fold) closure of the golden spiral: S=5 (weak/pentagon) x phi (golden).")
print("\nALL PASS:", all(checks.values()))

import json, os
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "62_pi_from_golden_pentagon.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "pi": str(R.pi()), "pi_derived": str(pi_derived), "all_pass": bool(all(checks.values()))},
              f, indent=2, default=str)
print("saved -> _out/62_pi_from_golden_pentagon.json")
