# =============================================================================
# 51_rotation_wick_flatten.sage
# TEST Tom's unlock DIRECTLY: rotation R + Wick rotation flatten it.
#   R    = the 4x8 Elser-Sloane matrix (entries = Brandt orbit-a eigenvalues
#          {0,+-1, phi, 1/phi, phi^2}), R R^T = (5+sqrt5) I_4   (conformal).
#   Wick = the Galois conjugation sqrt5 -> -sqrt5  (phi -> -1/phi), which is
#          the framework's Wick rotation (4.5.2b, 11.6.4) and swaps Shell 1 <-> Shell 2.
#
# Per E8 root r: Euclidean shell norm |R r|^2 (two shells, NOT flat alone);
# Galois-conjugate norm |Rbar r|^2; the FIELD NORM |R r|^2 * |Rbar r|^2 (the
# rotation AND its Wick conjugate together); and a Wick-Lorentzian norm.
# Read which one is FLAT (uniform across all 240 roots).
#
# DATE: 2026-06-29
# =============================================================================

from sage.all import *

print("=" * 72)
print(" ROTATION R + WICK (Galois) -- WHAT BECOMES FLAT?")
print("=" * 72)

sq5 = AA(5).sqrt()
phi  = (1 + sq5) / 2
phib = (1 - sq5) / 2          # Galois conjugate of phi = -1/phi  (the Wick rotation)

def Rmat(g):
    # the Elser-Sloane 4x8 matrix with golden generator g
    return matrix(AA, [
        [1,    g,    0, -1,   g,   0, 0,     0],
        [g,    0,    1,  g,   0,  -1, 0,     0],
        [0,    1,    g,  0,  -1,   g, 0,     0],
        [0,    0,    0,  0,   0,   0, g*g,  1/g],
    ])

R    = Rmat(phi)              # the rotation
Rbar = Rmat(phib)            # the Wick-rotated (Galois conjugate) rotation

print("\n  R R^T = (5+sqrt5) I_4 ? %s" %
      (R * R.transpose() == (5 + sq5) * identity_matrix(AA, 4)))

# build the 240 E8 roots
from itertools import combinations, product
roots = []
for i, j in combinations(range(8), 2):
    for si, sj in product([1, -1], repeat=2):
        v = [0] * 8; v[i], v[j] = si, sj
        roots.append(vector(QQ, v))
for s in product([1, -1], repeat=8):
    if s.count(-1) % 2 == 0:
        roots.append(vector(QQ, [QQ(x) / 2 for x in s]))
print("  |Phi(E8)| = %d roots" % len(roots))

# ---------------------------------------------------------------------------
# per root: Euclidean shell norm, Galois-conjugate norm, FIELD NORM (product)
# ---------------------------------------------------------------------------
eucl, conj, fieldnorm, wick = [], [], [], []
for r in roots:
    p  = R * r
    pb = Rbar * r
    ne  = sum(x*x for x in p)        # |R r|^2          (Euclidean shell)
    nb  = sum(x*x for x in pb)       # |Rbar r|^2       (Wick conjugate)
    fn  = ne * nb                    # field norm = rotation * Wick together
    # Wick-Lorentzian: flip the phason (4th) coordinate signature (Euclid -> Lorentz)
    nl  = p[0]**2 + p[1]**2 + p[2]**2 - p[3]**2
    eucl.append(ne); conj.append(nb); fieldnorm.append(fn); wick.append(nl)

def summarize(name, vals):
    s = sorted(set(AA(v) for v in vals))
    uniq = [QQ(v) if v in QQ else v for v in s]
    flat = (len(s) == 1)
    print("  %-26s distinct values: %d   %s" %
          (name, len(s), "FLAT (uniform!)" if flat else ""))
    if len(s) <= 4:
        print("        values = %s" % [str(v.radical_expression() if hasattr(v,'radical_expression') else v) for v in s])
    return flat

print("\n  per-root quantities over all 240 roots:")
print("  " + "-" * 60)
summarize("Euclidean  |R r|^2", eucl)
summarize("Wick conj  |Rbar r|^2", conj)
flat_field = summarize("FIELD NORM |R r|^2*|Rbar r|^2", fieldnorm)
summarize("Wick-Lorentz (3,1) norm", wick)

# ---------------------------------------------------------------------------
# the dim-0 (box phi)^2 propagator: 1/k^4.  bare = 1/|R r|^4 (two values);
# rotation+Wick = 1/(|R r|^2 |Rbar r|^2)^2 = 1/(fieldnorm)^2.  flat?
# ---------------------------------------------------------------------------
print("\n  dim-0 propagator 1/k^4 on the projected roots:")
print("  " + "-" * 60)
bare = sorted(set(AA(1)/AA(v)**2 for v in eucl))
print("    bare      1/|R r|^4              : %d distinct values  %s" %
      (len(bare), "" if len(bare)>1 else "FLAT"))
rw = sorted(set(AA(1)/AA(v)**2 for v in fieldnorm))
print("    rot+Wick  1/(|R r|^2|Rbar r|^2)^2: %d distinct values  %s" %
      (len(rw), "<<< FLAT (scale-invariant!)" if len(rw)==1 else ""))

print("\n" + "=" * 72)
print(" READ: the quantity with 1 distinct value is what R+Wick flattens.")
print("=" * 72)
