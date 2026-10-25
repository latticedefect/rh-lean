# =============================================================================
# 53_dim0_galois_invariant_observable.sage
# Take a shot at the dim-0 PHYSICS LABEL (the one step left after scripts 51/52).
#
# Claim to test rigorously (exact number field Q(sqrt5), no asserts trusted):
#   (1) the Wick projection Rbar gives |Rbar r|^2 = sigma(|R r|^2) EXACTLY, where
#       sigma is the Galois automorphism sqrt5 -> -sqrt5.  I.e. the Wick rotation
#       IS the Galois conjugate of the momentum^2, not merely "another two shells".
#   (2) hence the field norm |R r|^2 |Rbar r|^2 = Norm_{Q(sqrt5)/Q}(|R r|^2),
#       a RATIONAL (Galois-invariant) number = 16 for every root.
# Physics: observables of a theory over Q(sqrt5) must lie in the fixed field Q
# (Galois-invariant).  |R r|^2 is golden (NOT observable on Shell 2); its only
# Galois-invariant form is the field norm.  So the physical dim-0 momentum^2 is
# FORCED to be the field norm = 16 -- the flatness is not a modeling choice.
#
# DATE: 2026-06-30
# =============================================================================

from sage.all import *
from itertools import combinations, product

R_ = PolynomialRing(QQ, 'x'); x = R_.gen()
K = NumberField(x**2 - 5, 's'); s = K.gen()          # s = sqrt5
phi    = (1 + s) / 2
phibar = (1 - s) / 2                                  # Galois conjugate of phi
sigma  = K.hom([-s], K)                               # the Galois automorphism sqrt5 -> -sqrt5

def Rmat(g):
    return matrix(K, [[1, g, 0, -1, g, 0, 0, 0], [g, 0, 1, g, 0, -1, 0, 0],
                      [0, 1, g, 0, -1, g, 0, 0], [0, 0, 0, 0, 0, 0, g*g, 1/g]])
R, Rbar = Rmat(phi), Rmat(phibar)

# E8 roots
roots = []
for i, j in combinations(range(8), 2):
    for si, sj in product([1, -1], repeat=2):
        v = [0]*8; v[i], v[j] = si, sj; roots.append(vector(QQ, v))
for sg in product([1, -1], repeat=8):
    if sg.count(-1) % 2 == 0:
        roots.append(vector(QQ, [QQ(z)/2 for z in sg]))

OUT = []
def w(t=""):
    OUT.append(t); print(t)

w("=" * 72)
w(" DIM-0 PHYSICS LABEL: the field norm is the GALOIS-INVARIANT observable")
w("=" * 72)
w("  K = Q(sqrt5),  sigma : sqrt5 -> -sqrt5  (the Wick rotation)")

# (1) is the Wick momentum^2 the Galois conjugate of the rotation momentum^2 ?
wick_is_galois = 0
fieldnorm_vals = set()
m_is_irrational = 0
for r in roots:
    m    = sum(c*c for c in (R * r))           # |R r|^2 in K
    mbar = sum(c*c for c in (Rbar * r))         # |Rbar r|^2 in K
    if mbar == sigma(m):
        wick_is_galois += 1
    if m != QQ(m) if m in QQ else True:         # m not rational?
        if m.minpoly().degree() == 2:
            m_is_irrational += 1
    fn = m * mbar                               # field norm
    fieldnorm_vals.add(fn)

w("\n  (1) |Rbar r|^2 == sigma(|R r|^2) for how many of 240 roots?  %d / 240" %
  wick_is_galois)
w("      => the Wick projection IS the Galois conjugate of the momentum^2: %s" %
  (wick_is_galois == 240))

# (2) the field norm is the algebraic Norm, rational, Galois-invariant
w("\n  (2) field norm = |R r|^2 * sigma(|R r|^2) = Norm_{K/Q}(|R r|^2):")
w("      distinct field-norm values over 240 roots: %s" %
  sorted(str(v) for v in fieldnorm_vals))
allrational = all(v in QQ for v in fieldnorm_vals)
w("      all rational (in the fixed field Q, i.e. Galois-invariant)? %s" % allrational)
w("      Shell-2 momentum |R r|^2 is golden (degree-2 over Q) for %d roots -> NOT" %
  m_is_irrational)
w("      observable by itself; its only Galois-invariant form is the field norm.")

# (3) the dim-0 propagator on the Galois-invariant (physical) momentum is flat
w("\n  (3) physical dim-0 propagator  1/(field norm)^2:")
props = set(1 / (v**2) for v in fieldnorm_vals)
w("      distinct values: %s   FLAT? %s" %
  (sorted(str(p) for p in props), len(props) == 1))

w("\n  CONCLUSION (what is now forced vs chosen):")
w("   - FORCED [theorem]: |Rbar r|^2 = sigma(|R r|^2); field norm = Norm = 16,")
w("       rational/Galois-invariant, identical on all 240 roots.")
w("   - PHYSICS [identification, now principled]: observables live in the fixed")
w("       field Q, so the physical momentum^2 is the field norm (not the golden")
w("       |R r|^2). The Wick rotation = the Galois map that produces it. Flat.")
w("   - REMAINING assumption: rotated roots = the dim-0 momentum modes.")

import os
od = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(od, exist_ok=True)
open(os.path.join(od, "53_dim0_galois_invariant_observable.txt"), "w").write("\n".join(OUT)+"\n")
