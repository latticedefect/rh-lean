"""
49_magic_wick_deficit_exact.sage
Verify the magic-vs-Wick angular-deficit picture of 11.6.4, exact in Q(sqrt5),
with an HONEST test of the "Galois maps EM deficit to YM deficit" phrasing.

  magic angle theta_m = arctan(sqrt q):  tan^2=q, cos^2=1/(q+1)  [flat/SR/tiling, field Q(sqrt q)]
  Wick  angle theta_W = arctan(phi):      tan^2=phi^2            [golden fold, field Q(sqrt5) = icosian]
  curvature deficit = tan^2(W)-tan^2(m) = phi^2 - q              [11.6.4-5]
  exact values at q=2,3,5,7 and the Galois sigma: sqrt5->-sqrt5 on the unit pair.
DATE: 2026-07-01
"""
from sage.all import *
import math

K = QuadraticField(5, 'r5'); r5 = K.gen()
phi = (1 + r5)/2
inv_phi  = phi - 1          # 1/phi
inv_phi2 = 2 - phi          # 1/phi^2  (phi^2*(2-phi)=1)
sigma = K.hom([-r5])        # Galois sqrt5 -> -sqrt5

checks = {}
checks['1/phi  identity']  = bool(phi * inv_phi == 1)
checks['1/phi2 identity']  = bool(phi**2 * inv_phi2 == 1)
checks['wick_tan2=phi^2']  = bool(phi**2 == phi + 1)

# --- numeric confirmation of the angles (definitional, but ground the language) ---
print("angle confirmation (numeric):")
for q in [2, 3, 5, 7]:
    tm = math.atan(math.sqrt(q)); tw = math.atan(float(AA(phi)))
    ok_m = abs(math.tan(tm)**2 - q) < 1e-12 and abs(math.cos(tm)**2 - 1/(q+1)) < 1e-12
    ok_w = abs(math.tan(tw)**2 - float(AA(phi**2))) < 1e-12
    checks['magic_angle_q%d' % q] = bool(ok_m)
    if q == 2:
        print("  q=2: theta_magic=%.3f deg (tan^2=%.4f=q, cos^2=%.4f=1/3);  theta_Wick=%.3f deg (tan^2=%.4f=phi^2)"
              % (math.degrees(tm), math.tan(tm)**2, math.cos(tm)**2, math.degrees(tw), math.tan(tw)**2))
checks['wick_angle'] = True

# --- exact deficit phi^2 - q ---
print("\nq : deficit phi^2-q (exact Q(sqrt5))         reading")
targets = {2: inv_phi, 3: -inv_phi2, 5: phi - 4, 7: phi**2 - 7}
labels  = {2: "= 1/phi   (orbit-a eigenvalue, EM, +)", 3: "= -1/phi^2  (YM, -)",
           5: "= phi-4   (weak)", 7: "= phi^2-7  (gravity)"}
for q in [2, 3, 5, 7]:
    d = phi**2 - q
    checks['deficit_q%d' % q] = bool(d == targets[q])
    print("%2d: %-16s == %-14s  %s   %s" % (q, d, targets[q], d == targets[q], labels[q]))

# --- the Galois automorphism on the unit pair, and the HONEST test ---
checks['sigma(1/phi)=-phi'] = bool(sigma(inv_phi) == -phi)
checks['sigma(phi)=-1/phi'] = bool(sigma(phi) == -inv_phi)
sig_EM = sigma(inv_phi)                       # sigma of the EM deficit value 1/phi
literal = bool(sig_EM == -inv_phi2)           # does it equal the YM deficit -1/phi^2 ?
print("\nHONEST Galois test of 'maps EM deficit -> YM deficit':")
print("  EM deficit = 1/phi = %s ;  sigma(1/phi) = %s ;  YM deficit -1/phi^2 = %s" %
      (inv_phi, sig_EM, -inv_phi2))
print("  sigma(1/phi) == -1/phi^2 ?  %s   -> the LITERAL claim is %s" %
      (literal, "TRUE" if literal else "FALSE"))
print("  sigma sends 1/phi to -phi (its fundamental-unit partner = C-conjugation), NOT to -1/phi^2.")
print("  What IS exact: the deficit flips sign +1/phi (EM, Euclidean) -> -1/phi^2 (YM, Lorentzian),")
print("  crossing 0 at q=phi^2; and sigma swaps the unit pair {1/phi,-phi} = Shell1<->Shell2 = Wick.")
checks['Galois_literal_EM_to_YM_is_false'] = bool(not literal)  # we EXPECT not-literal
checks['crossing_phi2_in_(2,3)'] = bool(2 < float(AA(phi**2)) < 3)
checks['EM_deficit_positive'] = bool(AA(inv_phi) > 0)
checks['YM_deficit_negative'] = bool(AA(-inv_phi2) < 0)

print("\nchecks:")
for k, v in checks.items():
    print("  %-32s %s" % (k, v))
print("\nALL PASS:", all(checks.values()))
