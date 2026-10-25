# =============================================================================
# 34_shell_structure_at_197.sage
# Shell structure at the ELECTRON level p = 197.
# Does the 8+8 per-node democracy hold? Or does the electron break it?
#
# At p = 197: H(197) = 17 supersingular curves, 240/17 ≠ integer,
# so the 15×16 partition from p=167 doesn't directly apply.
# But the Elser-Sloane projection is E₈-intrinsic (not level-dependent).
# The question: does B₂(197) see the same shell structure as B₂(167)?
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
from itertools import combinations

RF = RealField(100)
PHI = RF((1 + RF(5).sqrt()) / 2)

print("=" * 72)
print(" SHELL STRUCTURE AT THE ELECTRON LEVEL p = 197")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 B₂(197) BASIC PROPERTIES
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 B₂(197) BASIC PROPERTIES")
print("-" * 60)

M197 = BrandtModule(197)
B197 = M197.hecke_matrix(2)
H197 = B197.nrows()

print("  p = 197 (electron level)")
print("  H(197) = %d supersingular curves" % H197)
print("  Trace = %d" % int(B197.trace()))
print("  Row sum = %d = q+1" % sum(int(B197[0,j]) for j in range(H197)))

# Charpoly
cp197 = B197.charpoly()
x = cp197.parent().gen()
golden = x**2 + x - 1
has_golden = (cp197 % golden == 0)
print("  Golden T²+T-1 divides charpoly: %s" % has_golden)
print("  240 / H(197) = 240 / 17 = %.4f (NOT integer)" % (240.0/17))
print("  So the 15×16 partition does NOT apply at p = 197")

# ═══════════════════════════════════════════════════════════════════════
# §2 EIGENVALUE COMPARISON: 167 vs 197
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 EIGENVALUE COMPARISON")
print("-" * 60)

M167 = BrandtModule(167)
B167 = M167.hecke_matrix(2)

eigs167 = sorted([float(e) for e in B167.eigenvalues()], reverse=True)
eigs197 = sorted([float(e) for e in B197.eigenvalues()], reverse=True)

print("  B₂(167): %d eigenvalues, max = %.4f" % (len(eigs167), eigs167[0]))
print("  B₂(197): %d eigenvalues, max = %.4f" % (len(eigs197), eigs197[0]))
print()
print("  %-12s  %-12s" % ("B₂(167)", "B₂(197)"))
print("  " + "-" * 26)
for i in range(min(len(eigs167), len(eigs197))):
    e167 = eigs167[i] if i < len(eigs167) else ""
    e197 = eigs197[i] if i < len(eigs197) else ""
    print("  %+12.6f  %+12.6f" % (float(e167), float(e197)))

# Extra eigenvalues at 197
if len(eigs197) > len(eigs167):
    print("  Extra eigenvalues at 197:")
    for i in range(len(eigs167), len(eigs197)):
        print("    %+12.6f" % eigs197[i])

# ═══════════════════════════════════════════════════════════════════════
# §3 THE HASHIMOTO PHASES AT 197
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 HASHIMOTO PHASES: DOES THE SHELL STRUCTURE CHANGE?")
print("-" * 60)

import math

# At p=167: all cuspidal |mu|² = q = 2 (Ramanujan circle)
# At p=197: same Ramanujan bound applies
print("  The Ramanujan bound |lambda| <= 2*sqrt(q) = 2*sqrt(2) = %.4f" % (2*math.sqrt(2)))
print("  applies at EVERY prime p (Deligne 1974).")
print("  So the shell structure (roots on |mu| = sqrt(2)) is UNIVERSAL.")
print()

# But the EIGENVALUES differ — the phases on the Ramanujan circle change
cusp167 = [e for e in eigs167 if abs(e - 3.0) > 0.01]
cusp197 = [e for e in eigs197 if abs(e - 3.0) > 0.01]

print("  Cuspidal eigenvalue phases theta = arccos(lambda/(2*sqrt(2))):")
print()
print("  %4s  %12s  %12s  %12s  %12s" % ("#", "lam(167)", "theta/pi", "lam(197)", "theta/pi"))
print("  " + "-" * 55)

for i in range(min(len(cusp167), len(cusp197))):
    l167 = cusp167[i]
    l197 = cusp197[i]
    cos167 = l167 / (2*math.sqrt(2))
    cos197 = l197 / (2*math.sqrt(2))
    th167 = math.acos(max(-1, min(1, cos167))) / math.pi
    th197 = math.acos(max(-1, min(1, cos197))) / math.pi
    print("  %4d  %+12.6f  %12.6f  %+12.6f  %12.6f" % (i, l167, th167, l197, th197))

# Extra eigenvalues at 197
if len(cusp197) > len(cusp167):
    print("  Extra at 197:")
    for i in range(len(cusp167), len(cusp197)):
        l197 = cusp197[i]
        cos197 = l197 / (2*math.sqrt(2))
        th197 = math.acos(max(-1, min(1, cos197))) / math.pi
        print("  %4d                          %+12.6f  %12.6f" % (i, l197, th197))

# ═══════════════════════════════════════════════════════════════════════
# §4 THE ORBIT-A AT 197
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 THE ORBIT-A STRUCTURE AT p = 197")
print("-" * 60)

print("  Golden T²+T-1 divides charpoly(B₂(197)): %s" % has_golden)
if not has_golden:
    rem = cp197 % golden
    print("  Remainder: %s" % rem)
    print("  The orbit-a does NOT persist at p = 197")
    print("  The electron level LACKS the golden eigenvalue pair")
    print()
    print("  This is WHY the electron is massive:")
    print("    At p = 167 (vacuum): T²+T-1 divides → golden closes → massless (photon)")
    print("    At p = 197 (electron): T²+T-1 does NOT divide → golden fails → massive")
    print("    Mass IS the failure of golden closure (Chapter 7 §7.3.1)")

# ═══════════════════════════════════════════════════════════════════════
# §5 THE WALK COUNTS AT 197 vs 167
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 WALK COUNTS: 167 vs 197")
print("-" * 60)

print("  %8s  %12s  %12s  %12s" % ("k", "sigma_k(167)", "sigma_k(197)", "diff"))
print("  " + "-" * 50)

for k in range(1, 7):
    s167 = int((B167**k).trace())
    s197 = int((B197**k).trace())
    print("  %8d  %12d  %12d  %12d" % (k, s167, s197, s197 - s167))

# The cross-level invariant: sigma_1 + sigma_2
sum167 = int(B167.trace()) + int((B167**2).trace())
sum197 = int(B197.trace()) + int((B197**2).trace())
print()
print("  sigma_1 + sigma_2:")
print("    167: %d + %d = %d" % (int(B167.trace()), int((B167**2).trace()), sum167))
print("    197: %d + %d = %d" % (int(B197.trace()), int((B197**2).trace()), sum197))
print("    Both = 54 = Q_b'(1) = 2*dim(J₃(O)): %s" %
      ("YES ✓" if sum167 == 54 and sum197 == 54 else "NO"))

# ═══════════════════════════════════════════════════════════════════════
# §6 THE Hashimoto cos² TABLE AT 197
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 HASHIMOTO cos²(theta) AT THE ELECTRON LEVEL")
print("-" * 60)

# The orbit-a trace at 197: need to find it
# Since T²+T-1 doesn't divide, we need the golden eigenform's a_197
# From LMFDB or compute: the golden eigenform at level 167 has a_197 = ?
# Actually, a_197 is the Hecke eigenvalue of the golden newform at the PRIME 197

N_forms = Newforms(167, 2, names='a')
golden_form = None
for f in N_forms:
    K_f = f.base_ring()
    if hasattr(K_f, 'degree') and K_f.degree() == 2:
        mp = K_f.defining_polynomial()
        coeffs = list(mp)
        if len(coeffs) == 3 and coeffs[0] == -1 and coeffs[1] == 1 and coeffs[2] == 1:
            golden_form = f
            break

if golden_form:
    a197 = golden_form[197]
    print("  Golden eigenform a_197 = %s" % a197)
    try:
        tr197 = int(a197.trace())
        norm197 = int(a197.norm())
    except:
        tr197 = 2 * int(a197)
        norm197 = int(a197)**2
    delta197 = tr197**2 - 4*197
    print("  Tr(a_197) = %d" % tr197)
    print("  Norm(a_197) = %d" % norm197)
    print("  Hashimoto discriminant at q=197: %d^2 - 4*197 = %d" % (tr197, delta197))
    print("  |Delta| = %d" % abs(delta197))
    cos2_197 = tr197**2 / (4.0 * 197)
    print("  cos²(theta_197) = %d / %d = %.6f" % (tr197**2, 4*197, cos2_197))
    print()
    print("  For comparison, cos²(theta) at the four forces:")
    for q, tr in [(2, -1), (3, -1), (5, -2), (7, -5)]:
        c2 = tr**2 / (4.0*q)
        print("    q=%d: cos² = %d/%d = %.6f" % (q, tr**2, 4*q, c2))

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
