r"""
81_elliptic_term_and_the_corners.sage

Following the corners of the Hartnoll-Yang billiard into the spectrum.

  The two orbifold corners of the PSL(2,Z) domain are the points of H fixed by
  its finite-order elements. They are Turok's two special cosmologies (receipt 80).
  They are also what contributes the ELLIPTIC term of the Selberg trace formula,
  which computes the spectrum of the billiard.

  1. verify the corners are fixed points: which element fixes which, and its order.
  2. the elliptic term across the framework levels: nu_2, nu_3, and the congruence
     conditions that kill them.
  3. the honest limit: an elliptic point is a CONICAL SINGULARITY of the domain
     (cone angle 2 pi / n), NOT a fixed point of the geodesic flow. Record the
     cone angles and state that no dynamical claim follows.

2026-09-04.
"""

import json
out = {}
C = ComplexField(140)
S = matrix(ZZ, [[0, -1], [1, 0]]); T = matrix(ZZ, [[1, 1], [0, 1]])

def act(M, z):
    a, b, c, d = M[0][0], M[0][1], M[1][0], M[1][1]
    return (a * z + b) / (c * z + d)

def psl_order(M):
    Mo = M; o = 1
    while Mo != identity_matrix(2) and Mo != -identity_matrix(2) and o < 12:
        Mo = Mo * M; o += 1
    return o

print("=== 1. the corners are fixed points of finite-order elements ===")
i = C(0, 1)
rR = C(1) / 2 + C(0, 1) * C(3).sqrt() / 2
rL = -C(1) / 2 + C(0, 1) * C(3).sqrt() / 2
rows = []
for nm, M, z in [('S', S, i), ('TS', T * S, rR), ('ST', S * T, rL)]:
    w = act(M, z); fx = abs(w - z) < C(10)**-30; o = psl_order(M)
    jv = C(elliptic_j(z))
    jstr = jv.real().str(digits=10) if abs(jv) > 1 else ("0 (|j| = %s)" % jv.abs().str(digits=3))
    print("  %-3s of order %d fixes %-32s   j = %s" % (nm, o, w.str(digits=12), jstr))
    rows.append({'element': nm, 'order': int(o), 'fixed_point': w.str(digits=20),
                 'fixed': bool(fx), 'j': jstr})
out['fixed_points'] = rows
print("  cone angle at an order-n elliptic point : 2 pi / n")
print("     order 2 (j = 1728) -> pi ;  order 3 (j = 0) -> 2 pi / 3")

print()
print("=== 2. the Selberg elliptic term across the framework levels ===")
print("%7s %9s %6s %6s %-24s" % ("p", "p mod 12", "nu_2", "nu_3", "elliptic term"))
lv = []
for p in [23, 67, 107, 167, 173, 181, 197, 263, 349]:
    G = Gamma0(p)
    n2, n3 = G.nu2(), G.nu3()
    v = "VANISHES" if (n2 == 0 and n3 == 0) else "present"
    print("%7d %9d %6d %6d %-24s" % (p, p % 12, n2, n3, v))
    lv.append({'p': int(p), 'p_mod_12': int(p % 12), 'nu2': int(n2), 'nu3': int(n3),
               'elliptic_vanishes': bool(n2 == 0 and n3 == 0),
               'legendre_m1': int(legendre_symbol(-1, p)), 'legendre_m3': int(legendre_symbol(-3, p))})
out['levels'] = lv
print()
print("  nu_2 = 0  iff  (-1/p) = -1  iff  p = 3 mod 4")
print("  nu_3 = 0  iff  (-3/p) = -1  iff  p = 2 mod 3")
print("  both      iff  p = 11 mod 12")
G = Gamma0(167)
print()
print("  at 167 : index %d, genus %d, nu_2 = nu_3 = 0" % (G.index(), G.genus()))
print("  trace formula there: identity + hyperbolic + parabolic, no elliptic term.")

print()
print("=== 3. the limit, stated ===")
print("  an elliptic point is fixed by an element of the MODULAR GROUP, not by the")
print("  GEODESIC FLOW. It is a conical singularity of the quotient (cone angle")
print("  2 pi / n), not a periodic orbit. Nothing here says a trajectory at such a")
print("  point is non-chaotic, and no dynamical statement is claimed.")
out['limit'] = 'elliptic points are conical singularities of the domain, not fixed points of the flow'

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/81_elliptic_term_and_the_corners.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
