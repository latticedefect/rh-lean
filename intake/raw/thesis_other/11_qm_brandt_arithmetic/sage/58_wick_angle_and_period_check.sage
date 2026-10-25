r"""
58_wick_angle_and_period_check.sage

Checks on the complex-time / Wick material of Ch5 and Ch11.
  (1) the angular deficit phi^2 - q exactly in Q(sqrt 5) at q = 2,3,5,7.
  (2) the Galois involution sigma: sqrt5 -> -sqrt5 on the golden pair --
      does sigma(1/phi) equal -phi or -1/phi^2?
  (3) the Wick angle arctan(phi) against the magic angle arctan(sqrt q): are they
      the same object at any q, and is cos^2(theta_Wick) = (3-phi)/5?
  (4) Z_H(t) = Tr exp(-tH), H = 3I - B: is there an imaginary period?
      the orbit-a H-eigenvalue ratio and its irrationality.
  (5) the Ihara variable z(s) = 2 sqrt q cosh((s-1/2) log q): its imaginary period.
  (6) the Ch5 shell ratio: 12/17 and 17/12 against 1/sqrt2 and sqrt2.

2026-09-04.
"""

import json
out = {}
K.<r5> = QuadraticField(5)
phi = (1 + r5) / 2
R = RealField(200)

# ------------------------------------------------ 1. the angular deficit
print("=== 1. angular deficit phi^2 - q, exact in Q(sqrt5) ===")
dfs = []
for q in [2, 3, 5, 7]:
    d = phi**2 - q
    print("  q=%d : phi^2 - q = %-18s  = %s" % (q, d, R(d).str(digits=15)))
    dfs.append({'q': int(q), 'deficit': str(d), 'value': R(d).str(digits=25)})
print("  phi^2 - 2 == 1/phi   :", phi**2 - 2 == 1 / phi)
print("  phi^2 - 3 == -1/phi^2:", phi**2 - 3 == -1 / phi**2)
out['deficits'] = dfs
out['deficit_q2_is_inv_phi'] = bool(phi**2 - 2 == 1 / phi)
out['deficit_q3_is_neg_inv_phi2'] = bool(phi**2 - 3 == -1 / phi**2)

# ------------------------------------------------------ 2. Galois on the pair
print()
print("=== 2. Galois sigma: sqrt5 -> -sqrt5 ===")
sig = K.hom([-r5])
print("  sigma(1/phi)        :", sig(1 / phi), "=", R(sig(1 / phi)).str(digits=15))
print("  -phi                :", -phi, "=", R(-phi).str(digits=15))
print("  -1/phi^2            :", -1 / phi**2, "=", R(-1 / phi**2).str(digits=15))
print("  sigma(1/phi) == -phi     :", sig(1 / phi) == -phi)
print("  sigma(1/phi) == -1/phi^2 :", sig(1 / phi) == -1 / phi**2)
print("  sigma(3) == 3 (photon rational, sigma-fixed) :", sig(K(3)) == K(3))
out['galois'] = {'sigma_inv_phi': str(sig(1 / phi)), 'equals_neg_phi': bool(sig(1 / phi) == -phi),
                 'equals_neg_inv_phi2': bool(sig(1 / phi) == -1 / phi**2)}

# ------------------------------------------- 3. Wick angle vs magic angle
print()
print("=== 3. Wick angle arctan(phi) vs magic angle arctan(sqrt q) ===")
th_w = R(phi).arctan()
DEG = R(180) / R.pi()
print("  theta_Wick (deg)      :", (th_w * DEG).str(digits=18), "   tan^2 = phi^2 =", R(phi**2).str(digits=15))
print("  cos^2(theta_Wick)     :", (th_w.cos()**2).str(digits=18))
print("  (3 - phi)/5           :", R((3 - phi) / 5).str(digits=18))
print("  equal to 1e-40?       :", abs(th_w.cos()**2 - R((3 - phi) / 5)) < R(10)**(-40))
rows = []
for q in [2, 3, 5, 7]:
    th_m = R(q).sqrt().arctan()
    print("  q=%d magic (deg) = %-20s  Wick-magic (deg) = %s" %
          (q, (th_m * DEG).str(digits=15), ((th_w - th_m) * DEG).str(digits=12)))
    rows.append({'q': int(q), 'magic_deg': (th_m * DEG).str(digits=25),
                 'same_as_wick': bool(abs(th_w - th_m) < R(10)**(-30))})
print("  is the Wick angle equal to the magic angle at ANY of these q? :",
      any(r['same_as_wick'] for r in rows))
out['wick_vs_magic'] = {'theta_wick_deg': (th_w * DEG).str(digits=25),
                        'cos2_equals_3minusphi_over5': bool(abs(th_w.cos()**2 - R((3 - phi) / 5)) < R(10)**(-40)),
                        'per_q': rows}

# --------------------------------------- 4. Z_H imaginary period / temperature
print()
print("=== 4. H = 3I - B : orbit-a eigenvalues and periodicity ===")
mu_p = 3 - 1 / phi
mu_m = 3 + phi
print("  mu_+ = 3 - 1/phi :", mu_p, "=", R(mu_p).str(digits=18))
print("  mu_- = 3 + phi   :", mu_m, "=", R(mu_m).str(digits=18))
print("  (7-sqrt5)/2, (7+sqrt5)/2 match :", mu_p == (7 - r5) / 2, mu_m == (7 + r5) / 2)
ratio = mu_m / mu_p
print("  ratio mu_-/mu_+  :", ratio, "=", R(ratio).str(digits=18))
print("  (27 + 7 sqrt5)/22 match        :", ratio == (27 + 7 * r5) / 22)
print("  ratio is rational?             :", ratio in QQ)
print("  -> two incommensurable frequencies: Z_H is quasi-periodic, never periodic,")
print("     so H carries NO imaginary period and no temperature.")
out['H_periodicity'] = {'mu_plus': str(mu_p), 'mu_minus': str(mu_m), 'ratio': str(ratio),
                        'ratio_rational': bool(ratio in QQ),
                        'ratio_closed_form_ok': bool(ratio == (27 + 7 * r5) / 22)}

# ------------------------------------------- 5. the Ihara variable's period
print()
print("=== 5. z(s) = 2 sqrt q cosh((s - 1/2) log q) : imaginary period ===")
C = ComplexField(200)
for q in [2, 3, 5, 7]:
    lq = R(q).log()
    per = 2 * C.pi() * C(0, 1) / lq
    def z(s, q=q, lq=lq):
        return 2 * C(q).sqrt() * ((C(s) - C(1) / 2) * lq).cosh()
    s0 = C(0.3, 1.7)
    d = abs(z(s0) - z(s0 + per))
    print("  q=%d  period = 2 pi i / log q = %-24s  |z(s) - z(s+P)| = %s" %
          (q, (2 * R.pi() / lq).str(digits=15) + "i", d.str(digits=3)))
    out.setdefault('ihara_period', []).append(
        {'q': int(q), 'period_imag': (2 * R.pi() / lq).str(digits=25), 'defect': d.str(digits=6)})
print("  'temperature' log q / 2pi at q=2 :", (R(2).log() / (2 * R.pi())).str(digits=18))
out['ihara_temp_q2'] = (R(2).log() / (2 * R.pi())).str(digits=25)

# --------------------------------------------------- 6. the Ch5 shell ratio
print()
print("=== 6. Ch5 shell golden-content ratio ===")
print("  12/17          :", R(12) / 17)
print("  1/sqrt2        :", 1 / R(2).sqrt())
print("  rel. diff      :", (abs(R(12) / 17 - 1 / R(2).sqrt()) / (1 / R(2).sqrt())).str(digits=4))
print("  17/12          :", R(17) / 12)
print("  sqrt2          :", R(2).sqrt())
print("  rel. diff      :", (abs(R(17) / 12 - R(2).sqrt()) / R(2).sqrt()).str(digits=4))
out['shell_ratio'] = {'12_over_17': str(R(12) / 17), 'one_over_sqrt2': str(1 / R(2).sqrt()),
                      'rel_diff': (abs(R(12) / 17 - 1 / R(2).sqrt()) / (1 / R(2).sqrt())).str(digits=6)}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/58_wick_angle_and_period_check.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
