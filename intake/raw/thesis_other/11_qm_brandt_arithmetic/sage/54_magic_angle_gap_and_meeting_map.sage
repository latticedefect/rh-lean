r"""
54_magic_angle_gap_and_meeting_map.sage

Computes, on B = B_2(167) and on the magic angle theta(q) = arctan(sqrt q):
  (1) spectral data of B: charpoly factorisation, det, trace, golden factor and its roots;
  (2) Delta(q) = sec^2(theta) - 2 tan(theta), against (tan theta - 1)^2 and (sqrt q - 1)^2;
  (3) the meeting map q' + 1 = 4q/t^2 for sector traces t = -1 (golden), +2 (wild), q+1 (photon),
      and the closed form -(q-1)^2/(q+1)^2 for the photon;
  (4) the supplement of the Hashimoto phase, arccos(-t/(2 sqrt q)), against the magic angle
      arccos(1/sqrt(q'+1)) at q' = (4q - t^2)/t^2, at 200-bit precision;
  (5) the reality condition 4q/t^2 >= 1 against the Ramanujan bound |t| <= 2 sqrt q.

2026-09-04.
"""

import json

R = RealField(200)
DEG = R(180) / R.pi()
out = {}

# ---------------------------------------------------------------- 1. operator
M = BrandtModule(167)
B = M.hecke_matrix(2)
cp = B.charpoly()
fac = cp.factor()

out['dim'] = int(B.nrows())
out['trace_B'] = int(B.trace())
out['det_B'] = int(B.det())
out['charpoly'] = str(cp)
out['charpoly_factors'] = [[str(f), int(m)] for f, m in fac]

print("=== 1. operator B = B_2(167) ===")
print("dim        :", out['dim'])
print("trace B    :", out['trace_B'])
print("det B      :", out['det_B'])
print("|det B|    :", abs(out['det_B']))
print("charpoly factors:")
for f, m in fac:
    print("    (%s)^%d   deg %d" % (f, m, f.degree()))

T = cp.parent().gen()
golden = T**2 + T - 1
divides = (cp % golden == 0)
out['golden_divides_charpoly'] = bool(divides)
print("T^2 + T - 1 divides charpoly :", divides)
groots = sorted([R(r) for r in golden.roots(ring=QQbar, multiplicities=False)])
out['golden_roots'] = [r.str(digits=30) for r in groots]
phi = (1 + R(5).sqrt()) / 2
print("roots of T^2+T-1             :", [r.str(digits=20) for r in groots])
print("-phi, 1/phi                  :", (-phi).str(digits=20), (1/phi).str(digits=20))

# ------------------------------------------------- 2. magic-angle gap identity
print()
print("=== 2. Delta(q) = sec^2(theta) - 2 tan(theta),  theta = arctan(sqrt q) ===")
print("%4s %26s %26s %26s %12s" % ("q", "sec^2 - 2tan", "(tan-1)^2", "(sqrt q - 1)^2", "max |diff|"))
rows = []
for q in [1, 2, 3, 5, 7, 11, 13]:
    sq = R(q).sqrt()
    th = sq.arctan()
    sec2 = 1 / (th.cos()) ** 2
    tn = th.tan()
    a = sec2 - 2 * tn
    b = (tn - 1) ** 2
    c = (sq - 1) ** 2
    d = max(abs(a - b), abs(a - c), abs(b - c))
    print("%4d %26s %26s %26s %12s" % (q, a.str(digits=22), b.str(digits=22), c.str(digits=22), d.str(digits=3)))
    rows.append({'q': int(q), 'sec2_minus_2tan': a.str(digits=40), 'tan_minus_1_sq': b.str(digits=40),
                 'sqrt_q_minus_1_sq': c.str(digits=40), 'max_abs_diff': d.str(digits=6)})
out['gap_identity'] = rows

# ------------------------------------------------------------ 3. meeting map
print()
print("=== 3. meeting map  q' = 4q/t^2 - 1 ===")
print("%4s %14s %14s %18s %18s" % ("q", "golden t=-1", "wild t=+2", "photon t=q+1", "-(q-1)^2/(q+1)^2"))
mm = []
for q in [2, 3, 5, 7, 11, 13]:
    qg = QQ(4 * q) - 1
    qw = QQ(4 * q) / QQ(4) - 1
    qp = QQ(4 * q) / QQ((q + 1) ** 2) - 1
    cf = -QQ((q - 1) ** 2) / QQ((q + 1) ** 2)
    print("%4d %14s %14s %18s %18s" % (q, qg, qw, qp, cf))
    mm.append({'q': int(q), 'golden': str(qg), 'wild': str(qw),
               'photon': str(qp), 'photon_closed_form': str(cf), 'photon_agrees': bool(qp == cf)})
out['meeting_map'] = mm
print("photon closed form agrees at every q :", all(r['photon_agrees'] for r in mm))
print("|det B| =", abs(out['det_B']), " ; golden image of q=7 is", QQ(4*7) - 1)

# ------------------------------- 4. Hashimoto supplement vs magic angle at q'
print()
print("=== 4. arccos(-t/(2 sqrt q))  vs  arccos(1/sqrt(q'+1)),  q' = (4q - t^2)/t^2,  t = -1 ===")
print("%4s %10s %26s %26s %12s" % ("q", "q'", "supplement (deg)", "magic at q' (deg)", "|diff| rad"))
sup = []
for q in [2, 3, 5, 7, 11, 13]:
    sq = R(q).sqrt()
    t = R(-1)
    lhs = (-t / (2 * sq)).arccos()
    qp = (4 * R(q) - t ** 2) / t ** 2
    rhs = (1 / (qp + 1).sqrt()).arccos()
    diff = abs(lhs - rhs)
    print("%4d %10s %26s %26s %12s" % (q, str(QQ(4 * q - 1)), (lhs * DEG).str(digits=22),
                                       (rhs * DEG).str(digits=22), diff.str(digits=3)))
    sup.append({'q': int(q), 'q_prime': int(4 * q - 1), 'supplement_deg': (lhs * DEG).str(digits=30),
                'magic_at_qprime_deg': (rhs * DEG).str(digits=30), 'abs_diff_rad': diff.str(digits=6)})
out['supplement_identity'] = sup

magic2 = (1 / R(3).sqrt()).arccos()
print("magic angle at q=2 (deg)  :", (magic2 * DEG).str(digits=22))
print("its double (deg)          :", (2 * magic2 * DEG).str(digits=22))
print("arccos(-1/3) (deg)        :", ((R(-1) / 3).arccos() * DEG).str(digits=22))
out['magic_q2_deg'] = (magic2 * DEG).str(digits=30)
out['tetrahedral_deg'] = ((R(-1) / 3).arccos() * DEG).str(digits=30)
out['tetrahedral_supplement_deg'] = (R(180) - (R(-1) / 3).arccos() * DEG).str(digits=30)

# ----------------------------------------------------- 5. reality condition
print()
print("=== 5. reality of the meeting angle:  4q/t^2 >= 1   vs   |t| <= 2 sqrt q ===")
print("%4s %8s %6s %12s %14s %8s" % ("q", "sector", "t", "4q/t^2>=1", "|t|<=2sqrt(q)", "agree"))
rc = []
for q in [2, 3, 5, 7, 11, 13]:
    for name, t in [('golden', -1), ('wild', 2), ('photon', q + 1)]:
        ca = (QQ(4 * q) / QQ(t ** 2) >= 1)
        cb = (abs(R(t)) <= 2 * R(q).sqrt())
        print("%4d %8s %6d %12s %14s %8s" % (q, name, t, ca, cb, ca == cb))
        rc.append({'q': int(q), 'sector': name, 't': int(t),
                   'four_q_over_t2_ge_1': bool(ca), 'ramanujan': bool(cb), 'agree': bool(ca == cb)})
out['reality_condition'] = rc
print("conditions agree in every row :", all(r['agree'] for r in rc))

import os
od = os.path.join(os.path.dirname(os.path.abspath('.')), '_out')
od = "/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out"
with open(os.path.join(od, '54_magic_angle_gap_and_meeting_map.json'), 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
