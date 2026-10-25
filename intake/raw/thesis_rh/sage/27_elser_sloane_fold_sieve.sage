"""
27_elser_sloane_fold_sieve.sage
The GENUINE Elser-Sloane projection R: R^8 -> R^4 (the golden / H4 fold) applied
to the E8 root system, and its role as the RH sieve boundary. (2026-06-30.)

Closes the gap flagged in sage_audit.md for 03 §1: there the golden fold is only
"r_c -> r_c/phi" (a bare division) and the identification with the Elser-Sloane
projection R is ASSERTED, never computed. Here R is built and applied to all 240
E8 roots; the fold factor phi falls out of the shell ratio of the real projection.

  R     = 4x8 conformal Elser-Sloane matrix, entries in {0,+-1, phi, 1/phi, phi^2}
          (= the Brandt orbit-a eigenvalues), with R R^T = (5+sqrt5) I_4.
  Rbar  = R with phi -> psi = (1-sqrt5)/2 = -1/phi. This IS the framework's Wick
          rotation (paper 5.2): the Galois map sqrt5 -> -sqrt5, which swaps the
          orbit-a pair {1/phi, -phi}.

Computed (data only):
  §1  R, Rbar; the conformal identity R R^T = (5+sqrt5) I_4.
  §2  project the 240 E8 roots: |R r|^2 (Euclidean shells), |Rbar r|^2 (Wick
      shells), and the FIELD NORM |R r|^2 * |Rbar r|^2 = Norm_{Q(sqrt5)/Q} -- is
      it flat (one rational value = the Galois/CPT-invariant observable)?
  §3  the fold factor: Shell2_radius / Shell1_radius. If = phi, the fold r -> r/phi
      is the genuine projection's shell ratio (NOT a bare division).
  §4  the Wick = Galois involution sigma on the shells: does it swap Shell1 <-> Shell2,
      and what is its fixed set (the sieve's reflection axis)?
  §5  r_c = 1/sqrt(q) under the fold -> r_c/phi (paper 4.2: lands inside the critical
      circle, the zero-free region by Theorem 3.1). The bridge {shell radius <-> spectral
      |u|} is the Miller-plane identification (paper 4.4) -- flagged identification-grade,
      NOT claimed as computed here.

Data only. Read the data, not the pass/fail bit.
"""
from sage.all import *

sq5 = AA(5).sqrt()
phi = (1 + sq5) / 2
psi = (1 - sq5) / 2                     # Galois conjugate of phi = -1/phi (Wick)

print("=" * 72)
print(" THE ELSER-SLOANE FOLD R: R^8 -> R^4  AND THE SIEVE BOUNDARY")
print("=" * 72)


# ── §1  the genuine 4x8 conformal projection R and its Wick conjugate Rbar ────
def Rmat(g):
    return matrix(AA, [
        [1, g, 0, -1,  g,  0,  0,     0],
        [g, 0, 1,  g,  0, -1,  0,     0],
        [0, 1, g,  0, -1,  g,  0,     0],
        [0, 0, 0,  0,  0,  0,  g * g, 1 / g],
    ])

R = Rmat(phi)
Rbar = Rmat(psi)
gram = R * R.transpose()
conformal = (gram == (5 + sq5) * identity_matrix(AA, 4))

print("\n§1  THE PROJECTION MATRICES")
print("-" * 60)
print("  R: 4x8, entries in {0,+-1,phi,1/phi,phi^2} (the Brandt orbit-a eigenvalues)")
print("  R R^T = (5+sqrt5) I_4 (conformal projection): %s" % conformal)
print("  Rbar = R[phi -> psi=(1-sqrt5)/2]  (Galois sqrt5->-sqrt5 = Wick, paper 5.2)")


# ── §2  project the 240 E8 roots; the field norm = Galois-invariant observable ─
from itertools import combinations, product
roots = []
for i, j in combinations(range(8), 2):
    for si, sj in product([1, -1], repeat=2):
        v = [0] * 8
        v[i], v[j] = si, sj
        roots.append(vector(QQ, v))
for s in product([1, -1], repeat=8):
    if s.count(-1) % 2 == 0:
        roots.append(vector(QQ, [QQ(x) / 2 for x in s]))
assert len(roots) == 240

eucl, conj, fieldnorm = [], [], []
for r in roots:
    p, pb = R * r, Rbar * r
    ne = sum(x * x for x in p)
    nb = sum(x * x for x in pb)
    eucl.append(ne)
    conj.append(nb)
    fieldnorm.append(ne * nb)


def distinct(vals):
    return sorted(set(AA(v) for v in vals))


def radicals(vals):
    out = []
    for v in vals:
        out.append(str(v.radical_expression() if hasattr(v, "radical_expression") else v))
    return out


de, dc, df = distinct(eucl), distinct(conj), distinct(fieldnorm)
print("\n§2  PROJECTION OF THE 240 E8 ROOTS")
print("-" * 60)
print("  |R r|^2    (Euclidean shells): %d distinct = %s" % (len(de), radicals(de)))
print("  |Rbar r|^2 (Wick shells)     : %d distinct = %s" % (len(dc), radicals(dc)))
print("  field norm |R r|^2*|Rbar r|^2: %d distinct = %s" % (len(df), radicals(df)))
in_QQ = all((AA(v) in QQ) for v in df)
print("  field norm FLAT (1 value): %s ;  in QQ (Galois/CPT-invariant): %s"
      % (len(df) == 1, in_QQ))
# shell membership counts
from collections import Counter
cnt = Counter(str(AA(v)) for v in eucl)
print("  Euclidean shell occupancy: %s" % dict(cnt))


# ── §3  the fold factor = Shell2_radius / Shell1_radius  (is it phi?) ──────────
print("\n§3  THE FOLD FACTOR (shell radius ratio)")
print("-" * 60)
if len(de) == 2:
    r1, r2 = AA(de[0]).sqrt(), AA(de[1]).sqrt()    # radii = sqrt of shell norms
    ratio = r2 / r1
    print("  Shell1 radius = sqrt(%s) = %.6f" % (radicals([de[0]])[0], float(r1)))
    print("  Shell2 radius = sqrt(%s) = %.6f" % (radicals([de[1]])[0], float(r2)))
    print("  Shell2/Shell1 radius ratio = %.10f" % float(ratio))
    print("  phi                        = %.10f" % float(phi))
    print("  fold factor == phi (the genuine r -> r/phi): %s" % bool(ratio == phi))
else:
    print("  (expected 2 Euclidean shells; got %d -- read the values above)" % len(de))


# ── §4  the Wick = Galois involution sigma on the shells (the reflection axis) ─
print("\n§4  THE WICK = GALOIS INVOLUTION sigma ON THE SHELLS")
print("-" * 60)
# sigma: sqrt5 -> -sqrt5 sends |R r|^2 (in Z[sqrt5]) to |Rbar r|^2. Track per root.
swap = 0
fixed = 0
for ne, nb in zip(eucl, conj):
    if AA(ne) == AA(nb):
        fixed += 1
    else:
        swap += 1
print("  per root: sigma sends |R r|^2 -> |Rbar r|^2")
print("  roots with |R r|^2 == |Rbar r|^2 (sigma-FIXED, in QQ): %d / 240" % fixed)
print("  roots with |R r|^2 != |Rbar r|^2 (sigma-SWAPPED)     : %d / 240" % swap)
print("  orbit-a eigenvalues {1/phi, -phi}: sigma swap 1/phi <-> -phi")
print("    1/phi          = %.6f" % float(1 / phi))
print("    sigma(1/phi)   = %.6f  (= -phi)" % float(-phi))
print("    fixed pts of sigma on {1/phi,-phi}: none (the pair is a 2-orbit)")
print("  => the sigma-invariant data lives in the fixed field QQ (the field norm, §2).")


# ── §5  r_c = 1/sqrt(q) under the fold (the boundary) -- bridge flagged ────────
print("\n§5  THE FOLD ON THE CRITICAL RADIUS r_c = 1/sqrt(q)")
print("-" * 60)
print("     q  force     r_c=1/sqrt(q)   r_c/phi (folded)   r_c/phi < r_c")
print("  " + "-" * 58)
for qv, force in [(2, "EM"), (3, "YM"), (5, "weak"), (7, "gravity")]:
    rc = 1.0 / float(qv) ** 0.5
    rf = rc / float(phi)
    print("  %4d %8s %14.6f %16.6f %12s" % (qv, force, rc, rf, str(rf < rc)))
print()
print("  Theorem 3.1: no Ihara zeros inside |u| < 1/sqrt(q); the fold sends the")
print("  critical circle r_c -> r_c/phi, strictly INTO the zero-free region.")
print("  BRIDGE (identification, paper 4.4): the shell radius (E8 geometry, §3) and")
print("  the spectral |u| (Ihara u-plane) are identified via the Miller-plane locus.")
print("  This script computes the E8 projection (§1-4); the geometry<->u-plane")
print("  identification is NOT computed here -- it is the named identification-grade step.")

print("\n" + "=" * 72)
print(" RECEIPT: genuine Elser-Sloane R applied to 240 E8 roots; field norm flat;")
print("   fold factor = shell radius ratio; sigma = Galois/Wick involution.")
print("=" * 72)
