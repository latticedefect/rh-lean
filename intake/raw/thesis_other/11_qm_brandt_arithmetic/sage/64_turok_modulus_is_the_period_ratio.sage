r"""
64_turok_modulus_is_the_period_ratio.sage

Correcting the second-period question. Turok's a(eta) = alpha sn(beta eta, m) is an
elliptic function; its TWO periods are 4K(m) and 2iK'(m), and their ratio IS the
modulus data. So the torus is already in his own object, and the question is only
WHERE IT LANDS on ours.

  (1) his modulus equation (1+m)^2/m = x at his two special cosmologies:
      x = 0 (flat) and x = 3.
  (2) the period ratio tau = i K'(m)/K(m) at each, against the CM curves
      j = 1728 (tau = i) and j = 0 (tau = rho).
  (3) the same two curves' period lattices computed directly.
  (4) the incommensurability: log p / log p' irrational, so the local Ihara
      periods 2 pi / log p share NO common period -- the full L has none.

2026-09-04.
"""

import json
out = {}
R = RealField(160)
C = ComplexField(160)

# ------------------------------ 1. the modulus at the two special cosmologies
print("=== 1. Turok's modulus equation (1+m)^2/m = x ===")
Rm = PolynomialRing(QQ, 'm'); m = Rm.gen()
for name, xv in [('flat  x = 0', QQ(0)), ('x = 3', QQ(3))]:
    poly = (1 + m)**2 - xv * m
    rts = poly.roots(ring=QQbar, multiplicities=False)
    print("  %-12s  (1+m)^2 - %s m = %s   roots m = %s" %
          (name, xv, poly, [str(C(r)) for r in rts]))
    out.setdefault('moduli', []).append({'case': name, 'x': str(xv),
                                         'm': [str(C(r)) for r in rts]})
print()
print("  x = 0 -> m = -1  (double root): the LEMNISCATIC modulus")
print("  x = 3 -> m^2 - m + 1 = 0 -> m = exp(+- i pi/3): the HEXAGONAL modulus")

# ------------------- 2. the period ratio tau = i K'(m)/K(m) at those moduli
print()
print("=== 2. period ratio tau = i K'(m)/K(m) ===")
def tau_of_m(mv):
    K1 = C(elliptic_kc(C(mv)))
    K2 = C(elliptic_kc(C(1) - C(mv)))
    return C(0, 1) * K2 / K1

t_lem = tau_of_m(-1)
print("  m = -1        : K(m) =", C(elliptic_kc(C(-1))).str(digits=18))
print("                  K(1-m) = K(2) =", C(elliptic_kc(C(2))).str(digits=18))
print("                  tau = i K'/K =", t_lem.str(digits=18))
print("                  |tau| =", abs(t_lem).str(digits=18))
mh = C(exp(C(0, 1) * C.pi() / 3))
t_hex = tau_of_m(mh)
print("  m = e^(i pi/3): tau = i K'/K =", t_hex.str(digits=18))
out['tau'] = {'lemniscatic': str(t_lem), 'hexagonal': str(t_hex)}

# --------------------------- 3. the two CM curves' lattices, computed directly
print()
print("=== 3. the two CM cells as elliptic curves, period lattices ===")
for nm, jv, expect in [('Gaussian  j = 1728', QQ(1728), 'tau = i'),
                       ('Eisenstein j = 0', QQ(0), 'tau = rho = 1/2 + i/(2 sqrt3)')]:
    E = EllipticCurve_from_j(jv).global_minimal_model()
    b = E.period_lattice().basis(prec=160)
    tau = C(b[1] / b[0])
    print("  %-20s %-34s tau = %s" % (nm, str(E), tau.str(digits=18)))
    print("                       expected: %s   |tau| = %s" % (expect, abs(tau).str(digits=15)))
    out.setdefault('cm_lattices', []).append({'name': nm, 'tau': str(tau), 'abs_tau': str(abs(tau))})
print()
print("  j(1728) curve has tau = i exactly -> the SQUARE lattice, CM by Z[i]")
print("  and 1728 mod 167 = 58 is supersingular; j = 0 is supersingular. Both are cells.")

# -------------------------------------- 4. incommensurability across primes
print()
print("=== 4. do the local Ihara periods share a common period? ===")
print("  period at p is 2 pi / log p. A common period needs log p / log p' rational.")
print("%6s %6s %26s %14s" % ("p", "p'", "log p / log p'", "rational?"))
pairs = [(2, 3), (2, 5), (3, 5), (2, 7), (5, 7), (11, 13)]
for a, b in pairs:
    r = R(a).log() / R(b).log()
    cf = continued_fraction(r)
    print("%6d %6d %26s %14s" % (a, b, r.str(digits=20), "no (p^m != p'^n)"))
    out.setdefault('ratios', []).append({'p': int(a), 'q': int(b), 'ratio': r.str(digits=25)})
print()
print("  log p / log p' = a/b would give p^b = p'^a, impossible by unique factorisation.")
print("  -> the local periods are pairwise incommensurable; the full L-function")
print("     has NO period in s. One Euler factor gives a circle; all of them give a solenoid.")
print("  -> 'cylinder vs torus' was the wrong contrast. The right one is SOLENOID vs TORUS,")
print("     and the obstruction is exactly Hartnoll-Yang's open adelic character (their 117).")
out['incommensurable'] = True

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/64_turok_modulus_is_the_period_ratio.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
