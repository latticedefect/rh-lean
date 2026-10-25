# =============================================================================
# 52_rotation_wick_verify.sage
# Paranoid independent verification of script 51 (rotation R x Wick = flat).
# No 'flat' gating, no trusted prints -- just raw min/max of the field norm
# (min==max==16 cannot be faked by a print), explicit per-root rows, an
# E8 root-system sanity check, and a by-hand root.
#
# DATE: 2026-06-29
# =============================================================================

from sage.all import *
from itertools import combinations, product

sq5 = AA(5).sqrt(); phi = (1 + sq5) / 2; phib = (1 - sq5) / 2   # phib = Galois conj (Wick)

def Rmat(g):
    return matrix(AA, [[1, g, 0, -1, g, 0, 0, 0], [g, 0, 1, g, 0, -1, 0, 0],
                       [0, 1, g, 0, -1, g, 0, 0], [0, 0, 0, 0, 0, 0, g*g, 1/g]])
R, Rbar = Rmat(phi), Rmat(phib)

OUT = []
def w(s=""):
    OUT.append(s); print(s)

# build E8 roots + SANITY: every root must have squared length 2
roots = []
for i, j in combinations(range(8), 2):
    for si, sj in product([1, -1], repeat=2):
        v = [0]*8; v[i], v[j] = si, sj; roots.append(vector(QQ, v))
for s in product([1, -1], repeat=8):
    if s.count(-1) % 2 == 0:
        roots.append(vector(QQ, [QQ(x)/2 for x in s]))

w("num roots: %d   all |r|^2 == 2 ? %s" %
  (len(roots), all(sum(x*x for x in r) == 2 for r in roots)))
w("R R^T == (5+sqrt5) I_4 ? %s" % (R*R.transpose() == (5+sq5)*identity_matrix(AA, 4)))

# RAW field norms -- no gating, just the numbers
fn = [(sum(x*x for x in (R*r))) * (sum(x*x for x in (Rbar*r))) for r in roots]
mn, mx = min(fn), max(fn)
w("field norm  min = %s   max = %s   ALL EQUAL ? %s" % (mn, mx, mn == mx))
w("how many != 16 : %d out of %d" % (sum(1 for v in fn if v != 16), len(fn)))

w("\nexplicit rows (index : |Rr|^2 , |Rbar r|^2 , product):")
for k in [0, 1, 60, 111, 112, 200, 239]:
    r = roots[k]; a = sum(x*x for x in (R*r)); b = sum(x*x for x in (Rbar*r))
    w("  #%3d  %-22s * %-22s = %s" % (k, a, b, a*b))

# BY HAND: root e0+e1 -> R r = (1+phi, phi, 1, 0) = (phi^2, phi, 1, 0)
r = vector(QQ, [1, 1, 0, 0, 0, 0, 0, 0])
Rr, Rbr = R*r, Rbar*r
w("\nby-hand root e0+e1:  R r = %s" % [str(x) for x in Rr])
w("  |Rr|^2 = %s   |Rbar r|^2 = %s   product = %s" %
  (sum(x*x for x in Rr), sum(x*x for x in Rbr),
   sum(x*x for x in Rr) * sum(x*x for x in Rbr)))

import os
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "52_rotation_wick_verify.txt"), "w") as f:
    f.write("\n".join(OUT) + "\n")
