r"""
55_q1_confluence_cross_chapter.sage

Cross-chapter checks on statements that meet at q = 1.
  (1) Ch13 13.1.21: the orbit-a sector Frobenius X^2 - tX + q at t = -1, q = 2;
      its roots mu_pm, |mu|^2, arg(mu_+), and the identity of the angle 180 - arg;
      against arccos(1/sqrt 8) and against the tetrahedral supplement arccos(1/3).
  (2) Ch8 8.1.4b: the colour trapping threshold V_c = (q-1)/sqrt q.
  (3) Ch11 (magic-angle list, chapter.md:189-196): the gap Delta(q) = (sqrt q - 1)^2.
  (4) The photon reality condition 4q/t^2 >= 1 at t = q+1.
  Reported together at q = 1, 2, 3, 5, 7, 11, 13.

2026-09-04.
"""

import json

R = RealField(200)
DEG = R(180) / R.pi()
out = {}

# ------------------------------------- 1. orbit-a sector Frobenius at q = 2
print("=== 1. orbit-a sector Frobenius  X^2 - tX + q,  t = -1, q = 2 ===")
Rx = PolynomialRing(QQ, 'X')
X = Rx.gen()
t_a, q_a = -1, 2
frob = X**2 - t_a * X + q_a
print("polynomial      :", frob)
print("discriminant    :", frob.discriminant())
roots = frob.roots(ring=QQbar, multiplicities=False)
mu_p = [r for r in roots if r.imag() > 0][0]
mu_m = [r for r in roots if r.imag() < 0][0]
mp = CC(mu_p)
print("mu_+            :", mp)
print("|mu_+|^2        :", R(abs(mu_p)**2).str(digits=25), "   (q =", q_a, ")")
arg_deg = R(arctan2(RR(mp.imag()), RR(mp.real()))) * DEG
print("arg(mu_+) (deg) :", arg_deg.str(digits=22))
supp = R(180) - arg_deg
print("180 - arg (deg) :", supp.str(digits=22))

magic_q7 = (1 / R(8).sqrt()).arccos() * DEG
tetra_supp = (R(1) / 3).arccos() * DEG
tetra = (R(-1) / 3).arccos() * DEG
magic_q2 = (1 / R(3).sqrt()).arccos() * DEG
print("arccos(1/sqrt8) = magic angle at q=7 (deg) :", magic_q7.str(digits=22))
print("   |180-arg  -  magic(q=7)|                :", abs(supp - magic_q7).str(digits=3))
print("arccos(1/3)  = tetrahedral supplement (deg):", tetra_supp.str(digits=22))
print("   |180-arg  -  tetra supplement|          :", abs(supp - tetra_supp).str(digits=6))
print("arccos(-1/3) = tetrahedral angle (deg)     :", tetra.str(digits=22))
print("magic angle at q=2 (deg)                   :", magic_q2.str(digits=22))
print("   is tetrahedral exactly 2x magic(q=2)?   :", abs(tetra - 2 * magic_q2).str(digits=3))

out['orbit_a_frobenius'] = {
    'polynomial': str(frob), 'discriminant': int(frob.discriminant()),
    'mu_plus': str(mp), 'abs_mu_sq': R(abs(mu_p)**2).str(digits=30),
    'arg_deg': arg_deg.str(digits=30), 'supplement_deg': supp.str(digits=30),
    'magic_at_q7_deg': magic_q7.str(digits=30),
    'diff_supp_vs_magic_q7': abs(supp - magic_q7).str(digits=6),
    'tetrahedral_supplement_deg': tetra_supp.str(digits=30),
    'diff_supp_vs_tetra_supp': abs(supp - tetra_supp).str(digits=6),
    'tetrahedral_deg': tetra.str(digits=30),
    'magic_at_q2_deg': magic_q2.str(digits=30),
    'tetra_minus_twice_magic': abs(tetra - 2 * magic_q2).str(digits=6)}

# ------------------------------------------------ 2-4. the q = 1 confluence
print()
print("=== 2-4. the three statements, tabulated ===")
print("%4s %22s %22s %14s %10s" % ("q", "gap (sqrt q - 1)^2", "V_c = (q-1)/sqrt q", "photon 4q/t^2", "real?"))
rows = []
for q in [1, 2, 3, 5, 7, 11, 13]:
    sq = R(q).sqrt()
    gap = (sq - 1) ** 2
    vc = (R(q) - 1) / sq
    tph = q + 1
    ratio = QQ(4 * q) / QQ(tph ** 2)
    real = (ratio >= 1)
    print("%4d %22s %22s %14s %10s" % (q, gap.str(digits=18), vc.str(digits=18), ratio, real))
    rows.append({'q': int(q), 'gap': gap.str(digits=30), 'V_c': vc.str(digits=30),
                 'photon_4q_over_t2': str(ratio), 'photon_angle_real': bool(real)})
out['q1_confluence'] = rows

z = rows[0]
print()
print("at q = 1 :  gap =", z['gap'][:12], " V_c =", z['V_c'][:12],
      " photon 4q/t^2 =", z['photon_4q_over_t2'], " real =", z['photon_angle_real'])
print("gap and V_c both vanish at q=1 :",
      bool(R(z['gap']) == 0 and R(z['V_c']) == 0))
print("photon angle real ONLY at q=1  :",
      bool(rows[0]['photon_angle_real'] and not any(r['photon_angle_real'] for r in rows[1:])))

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/55_q1_confluence_cross_chapter.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
