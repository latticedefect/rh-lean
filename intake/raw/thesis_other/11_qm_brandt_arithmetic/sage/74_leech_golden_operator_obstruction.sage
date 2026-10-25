r"""
74_leech_golden_operator_obstruction.sage

The cascade test at d = 24. Leech is ROOTLESS, so it has no Coxeter element and
M = C^6 + C^-6 cannot be built. This asks what CAN be established.

  1. verify the Leech construction arithmetically (Golay parameters, the three
     minimal-vector families and their counts).
  2. the necessary spectrum of a golden operator M on a rank-24 lattice:
     M^2 + M - I = 0 with eigenvalues 1/phi, -phi of equal multiplicity 12
     => trace and determinant are forced. State them.
  3. the PREDICTION if the fold continues: minimal vectors have norm 4, so the
     two shells would be 2 -+ 2/sqrt5 and the product 16/5.
  4. an honest obstruction: M = sigma + sigma^-1 for sigma of order 5 requires a
     FIXED-POINT-FREE order-5 automorphism. Show that no coordinate permutation
     of the Golay construction can supply one.

2026-09-04.
"""

import json
out = {}
R = RealField(140)
phi = (1 + R(5).sqrt()) / 2

# ---------------------------------------------- 1. the Leech construction
print("=== 1. the Golay code and the Leech minimal vectors ===")
G = codes.GolayCode(GF(2), extended=True)
print("  extended binary Golay :", G)
print("  [n, k, d] =", G.length(), G.dimension(), G.minimum_distance())
wts = {}
for c in G:
    w = c.hamming_weight()
    wts[w] = wts.get(w, 0) + 1
print("  weight enumerator :", dict(sorted(wts.items())))
octads = wts.get(8, 0)
print("  octads (weight 8) :", octads, " (759)")

fam = [("(+-2)^8 on an octad, even sign changes", 2**7 * octads),
       ("(-+3, +-1^23)", 24 * 2**12),
       ("(+-4^2, 0^22)", 4 * binomial(24, 2))]
tot = 0
print()
print("  minimal vectors of norm 4 (Leech, 1/sqrt8 scaling):")
for nm, c in fam:
    print("     %-42s %8d" % (nm, c))
    tot += c
print("     %-42s %8d" % ("TOTAL", tot))
print("  equals 196560 :", tot == 196560)
out['leech'] = {'golay': [int(G.length()), int(G.dimension()), int(G.minimum_distance())],
                'octads': int(octads), 'families': [[n, int(c)] for n, c in fam],
                'total': int(tot), 'matches_196560': bool(tot == 196560)}

# -------------------------------- 2. the forced spectrum of a golden operator
print()
print("=== 2. what a golden operator on a rank-24 lattice must look like ===")
print("  M^2 + M - I = 0  =>  eigenvalues in {1/phi, -phi}")
print("  a fold needs equal multiplicities 12 and 12, so")
tr = 12 * (1 / phi) + 12 * (-phi)
dt = ((1 / phi)**12) * ((-phi)**12)
print("     trace(M)  = 12(1/phi - phi) =", tr.str(digits=15), " = -12 exactly")
print("     det(M)    = (1/phi)^12 (-phi)^12 =", dt.str(digits=15), " = 1 exactly")
print("  (1/phi - phi = -1 and (1/phi)(-phi) = -1, so det = (-1)^12 = 1.)")
out['forced_spectrum'] = {'trace': int(round(float(tr))), 'det': int(round(float(dt)))}

# --------------------------------------------------- 3. the prediction
print()
print("=== 3. prediction if the fold continues at d = 24 ===")
print("  Leech minimal vectors have norm^2 = 4 (not 2), so the invariants scale:")
print("     trace   ||x_par||^2 + ||x_perp||^2 = 4")
print("     shells  2 -+ 2/sqrt5 =", (2 - 2 / R(5).sqrt()).str(digits=15), ",",
      (2 + 2 / R(5).sqrt()).str(digits=15))
print("     product = 4 - 4/5 =", (R(16) / 5).str(digits=15), " = 16/5")
print("  and, by the d=8 and d=16 pattern, 98280 vectors in each shell.")
print("  This is a FALSIFIABLE prediction, not a result.")
out['prediction'] = {'trace': int(4), 'product': str(QQ(16) / 5),
                     'shell_lo': (2 - 2 / R(5).sqrt()).str(digits=20),
                     'shell_hi': (2 + 2 / R(5).sqrt()).str(digits=20),
                     'shell_multiplicity_each': int(98280)}

# ---------------------------------------------- 4. the honest obstruction
print()
print("=== 4. why the d=8 route does not transfer ===")
print("  At d = 8 and 16, M = C^6 + C^-6 with C the Coxeter element of order 30.")
print("  Leech has NO roots, hence no reflection group and no Coxeter element.")
print()
print("  The natural substitute is M = sigma + sigma^-1 for sigma of order 5:")
print("  its eigenvalues are 2cos(2 pi k/5) in {1/phi, -phi}, and M^2 + M - I = 0")
print("  holds iff sigma is FIXED-POINT-FREE (no eigenvalue 1).")
print()
print("  Can a coordinate permutation of the Golay construction supply one?")
print("  An order-5 permutation of 24 points has cycle type 5^a 1^b with 5a + b = 24;")
print("  b == 24 mod 5 == 4, so b >= 4 and there are ALWAYS at least 4 fixed points:")
for a in range(0, 5):
    b = 24 - 5 * a
    if b >= 0:
        print("     a = %d five-cycles -> %2d fixed points" % (a, b))
print("  => no order-5 coordinate permutation is fixed-point-free on 24 points.")
print("  The required sigma must act non-monomially; Wilson's icosian construction")
print("  (1982) supplies it, and building it explicitly is the remaining work.")
out['obstruction'] = {'reason': 'Leech rootless: no Coxeter element',
                      'order5_perm_fixed_points_min': int(4),
                      'resolution': 'Wilson icosian construction, not built here'}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/74_leech_golden_operator_obstruction.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
