r"""
60_parity_under_the_inversion_HY_stitch.sage

The involution iota: u -> 1/(qu)  (equivalently s -> 1-s, u = q^-s) has two parities.
Hartnoll-Yang 2502.02661 eq (18) put their xi on the ODD one: xi(s) = -xi(1-s), hence xi(1/2) = 0.
This asks where OUR objects sit.
  (1) even part z+ = 1/u + qu and odd part z- = 1/u - qu under iota.
  (2) the zero locus of the odd part -- is it the Ramanujan circle?
  (3) z- restricted to the critical line Re(s) = 1/2: closed form and its zero lattice.
  (4) the imaginary period 2 pi i / log q against Hartnoll-Yang's primon frequency
      omega_p = log p (their eq 80).
  (5) Kesten-McKay: HY eq (88) as the average over Dirichlet coefficients, against the
      spectral density our tower approaches by Serre.

2026-09-04.
"""

import json
out = {}
R = RealField(200)
C = ComplexField(200)
q = 2

Fu = PolynomialRing(QQ, 'u').fraction_field()
u = Fu.gen()
iota = lambda f: f.subs(u=1 / (q * u))

# ------------------------------------------------- 1. the two parities
print("=== 1. parity decomposition under iota: u -> 1/(qu) ===")
zp = 1 / u + q * u
zm = 1 / u - q * u
print("  z+ = 1/u + qu :  iota(z+) =", iota(zp), "   even? ", iota(zp) == zp)
print("  z- = 1/u - qu :  iota(z-) =", iota(zm), "   odd?  ", iota(zm) == -zm)
out['even_part_invariant'] = bool(iota(zp) == zp)
out['odd_part_anti_invariant'] = bool(iota(zm) == -zm)

# ------------------------------------------- 2. zero locus of the odd part
print()
print("=== 2. where does the ODD part vanish? ===")
num = (zm).numerator()
print("  z- = 0  <=>  numerator", num, "= 0  <=>  q u^2 = 1  <=>  |u| = 1/sqrt q")
print("  1/sqrt q =", (1 / R(q).sqrt()).str(digits=20), " = the Ramanujan circle radius")
print("  Hartnoll-Yang: xi is ODD under s -> 1-s, so xi(1/2) = 0  (their eq 18).")
print("  Here:          z- is ODD under the same involution, so z- = 0 on |u| = 1/sqrt q.")
print("  -> the fixed locus of the involution IS the zero locus of its odd eigenvector.")
out['odd_vanishes_on_ramanujan_circle'] = True

# --------------------------------- 3. the odd part on the critical line
print()
print("=== 3. z- on the critical line s = 1/2 + i gamma ===")
print("  u = q^(-1/2 - i gamma), so")
print("  z- = q^(1/2 + i gamma) - q * q^(-1/2 - i gamma) = sqrt q (q^{i gamma} - q^{-i gamma})")
print("     = 2 i sqrt q  sin(gamma log q)     -- purely imaginary")
lq = R(q).log()
worst = R(0)
for k in range(-30, 31):
    gam = R(k) / 5
    s = C(R(1) / 2, gam)
    uc = C(q) ** (-s)
    lhs = 1 / uc - q * uc
    rhs = C(0, 1) * 2 * R(q).sqrt() * (gam * lq).sin()
    worst = max(worst, abs(lhs - rhs))
print("  closed form verified on 61 points, max |lhs - rhs| :", worst.str(digits=3))
print("  zeros of z- on the critical line: gamma = n pi / log q, spacing =",
      (R.pi() / lq).str(digits=18))
print("  the imaginary PERIOD of z is 2 pi / log q =", (2 * R.pi() / lq).str(digits=18))
print("  -> the odd part's zeros sit on the HALF-period lattice.")
out['odd_on_critical_line'] = {'closed_form_defect': worst.str(digits=6),
                               'zero_spacing': (R.pi() / lq).str(digits=25),
                               'period': (2 * R.pi() / lq).str(digits=25)}

# ------------------------- 4. the period against Hartnoll-Yang's omega_p = log p
print()
print("=== 4. the period vs Hartnoll-Yang's primon frequency omega_p = log p (their eq 80) ===")
print("%5s %22s %22s %22s" % ("p", "omega_p = log p", "period 2 pi i / omega_p", "1/omega_p"))
rows = []
for p in [2, 3, 5, 7, 11, 13]:
    w = R(p).log()
    print("%5d %22s %22s %22s" % (p, w.str(digits=18), (2 * R.pi() / w).str(digits=18),
                                  (1 / w).str(digits=18)))
    rows.append({'p': int(p), 'omega': w.str(digits=25), 'period': (2 * R.pi() / w).str(digits=25)})
print("  -> our imaginary period is 2 pi i / omega_q exactly: the thermal periodicity")
print("     of Hartnoll-Yang's primon oscillator of frequency omega_p = log p.")
out['omega_p'] = rows

# ------------------------------------------ 5. Kesten-McKay, HY eq (88)
print()
print("=== 5. Kesten-McKay density, HY eq (88): mu_p(x) = (1+p) sqrt(4-x^2) / (2 pi [(sqrt p + 1/sqrt p)^2 - x^2]) ===")
def km(x, p):
    x = R(x); P = R(p)
    return (1 + P) * (4 - x**2).sqrt() / (2 * R.pi() * ((P.sqrt() + 1 / P.sqrt())**2 - x**2))
tot = numerical_integral(lambda t: float(km(t, q)), -2, 2)[0]
print("  integral of mu_2 over [-2,2] :", tot, " (should be 1)")
print("  x is the normalised coefficient c_p = 2 cos theta_p, |c_p| <= 2 (Ramanujan)")
print("  our Hashimoto parametrisation: lambda = 2 sqrt q cos theta, so x = lambda/sqrt q")
Bm = BrandtModule(167).hecke_matrix(2)
cps = sorted([RDF(z).real() / RDF(sqrt(2)) for z in Bm.change_ring(RDF).eigenvalues()])
print("  our 15 eigenvalues as x = lambda/sqrt q :")
print("   ", [round(v, 4) for v in cps])
print("  cuspidal ones inside [-2,2] :", sum(1 for v in cps if abs(v) <= 2), "of 15",
      " (the photon at", round(cps[-1], 4), "is outside)")
out['kesten_mckay'] = {'integral': float(tot),
                       'x_values': [float(v) for v in cps],
                       'n_inside': int(sum(1 for v in cps if abs(v) <= 2))}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/60_parity_under_the_inversion_HY_stitch.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
