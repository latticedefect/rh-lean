# =============================================================================
# 41_orbit_b_isogeny_threshold_split.sage
# Test: does |lambda| = q = 2 split orbit-b EXACTLY 4+8?
#
# The claim: exactly 4 orbit-b eigenvalues of B₂(167) have |lambda| > q = 2,
# and exactly 8 have |lambda| < q = 2. No eigenvalue sits ON |lambda| = 2.
#
# This would mean: orbit-b splits at the isogeny degree itself.
# 4 super-flip modes (frequency > one flip) = sigma_1 = d=16 fold
# 8 sub-flip modes (frequency < one flip) = rank(E8) = d=24 fold
#
# Also test at other framework primes to see if this is 167-specific.
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
import math

print("=" * 72)
print(" ORBIT-B SPLIT AT |lambda| = q = 2: EXACT TEST")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 THE EXACT EIGENVALUES OF B₂(167)
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 EXACT EIGENVALUES")
print("-" * 60)

B = BrandtModule(167).hecke_matrix(2)
cp = B.charpoly()
T = cp.parent().gen()

golden = T**2 + T - 1
eisenstein = T - 3
Qb = cp // (eisenstein * golden)

print("  Q_b(T) = %s" % Qb)
print("  degree = %d" % Qb.degree())

# Get exact eigenvalues as algebraic numbers
eigs_all = sorted([float(e) for e in B.eigenvalues()], reverse=True)

# Identify orbit-b eigenvalues
phi_val = float((1 + sqrt(5)) / 2)
inv_phi = float(1 / phi_val)

orbitb_eigs = []
for e in eigs_all:
    if abs(e - 3.0) > 0.01 and abs(e - inv_phi) > 0.05 and abs(e + phi_val) > 0.05:
        orbitb_eigs.append(e)

orbitb_eigs.sort(key=lambda x: abs(x), reverse=True)

print("\n  12 orbit-b eigenvalues sorted by |lambda|:")
print("  %-4s  %-12s  %-12s  %-8s" % ("#", "lambda", "|lambda|", "|λ| > q?"))
print("  " + "-" * 40)

q = 2
above_q = 0
below_q = 0
on_q = 0

for i, e in enumerate(orbitb_eigs):
    ae = abs(e)
    if ae > q:
        above_q += 1
        marker = "ABOVE"
    elif ae < q:
        below_q += 1
        marker = "below"
    else:
        on_q += 1
        marker = "ON"
    print("  %-4d  %+12.6f  %12.6f  %s" % (i, e, ae, marker))

print("\n  RESULT:")
print("    |lambda| > q = %d: %d eigenvalues" % (q, above_q))
print("    |lambda| < q = %d: %d eigenvalues" % (q, below_q))
print("    |lambda| = q = %d: %d eigenvalues" % (q, on_q))
print()

if above_q == 4 and below_q == 8:
    print("    EXACT 4+8 SPLIT AT |lambda| = q ✓")
    print("    4 = sigma_1 (super-flip, d=16 fold)")
    print("    8 = rank(E8) (sub-flip, d=24 fold)")
else:
    print("    Split is %d+%d+%d (not 4+8)" % (above_q, below_q, on_q))

# ═══════════════════════════════════════════════════════════════════════
# §2 THE GAP AROUND |lambda| = q
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 THE GAP AROUND |lambda| = q = 2")
print("-" * 60)

abs_eigs = sorted([abs(e) for e in orbitb_eigs])
# Find the two eigenvalues straddling q = 2
below_nearest = max(ae for ae in abs_eigs if ae < q)
above_nearest = min(ae for ae in abs_eigs if ae > q)

gap_below = q - below_nearest
gap_above = above_nearest - q
total_gap = above_nearest - below_nearest

print("  Nearest |lambda| below q=2: %.6f (gap = %.6f)" % (below_nearest, gap_below))
print("  Nearest |lambda| above q=2: %.6f (gap = %.6f)" % (above_nearest, gap_above))
print("  Total gap straddling q=2: %.6f" % total_gap)
print()

# Compare to the Ramanujan bound
ramanujan = 2 * math.sqrt(q)
print("  Ramanujan bound 2*sqrt(q) = %.6f" % ramanujan)
print("  q / (2*sqrt(q)) = %.6f (= sqrt(q)/2 = 1/sqrt(2))" % (q / ramanujan))
print("  All 12 eigenvalues within Ramanujan bound? %s" %
      ("YES" if max(abs(e) for e in orbitb_eigs) <= ramanujan + 0.001 else "NO"))

# ═══════════════════════════════════════════════════════════════════════
# §3 THE SAME TEST AT OTHER FRAMEWORK PRIMES
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 THE |lambda| = q SPLIT AT OTHER FRAMEWORK PRIMES")
print("-" * 60)

print("  %-6s  %-6s  %-8s  %-8s  %-8s  %-12s" %
      ("p", "H(p)", "orbit-b", "|λ|>q", "|λ|<q", "split"))
print("  " + "-" * 55)

for p in [23, 67, 107, 167, 197, 263, 349]:
    try:
        Bp = BrandtModule(p).hecke_matrix(2)
        Hp = Bp.nrows()
        ep = sorted([float(e) for e in Bp.eigenvalues()], reverse=True)

        # Remove Eisenstein
        orb = [e for e in ep if abs(e - 3.0) > 0.01]

        # Remove orbit-a if golden divides charpoly
        cpp = Bp.charpoly()
        Tp = cpp.parent().gen()
        gp = Tp**2 + Tp - 1
        if cpp % gp == 0:
            orb = [e for e in orb if abs(e - inv_phi) > 0.05 and abs(e + phi_val) > 0.05]

        n_orb = len(orb)
        above = sum(1 for e in orb if abs(e) > q)
        below = sum(1 for e in orb if abs(e) < q)

        split_str = "%d+%d" % (above, below)
        if above == 4 and below == n_orb - 4:
            split_str += " (σ₁+rest)"

        print("  %-6d  %-6d  %-8d  %-8d  %-8d  %-12s" %
              (p, Hp, n_orb, above, below, split_str))
    except:
        print("  %-6d  error" % p)

# ═══════════════════════════════════════════════════════════════════════
# §4 WHAT THE 4 SUPER-FLIP MODES ARE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 THE 4 SUPER-FLIP MODES (|lambda| > q)")
print("-" * 60)

super_flip = sorted([e for e in orbitb_eigs if abs(e) > q], key=lambda x: x, reverse=True)
sub_flip = sorted([e for e in orbitb_eigs if abs(e) < q], key=lambda x: x, reverse=True)

print("  Super-flip (4 modes, |lambda| > 2):")
for e in super_flip:
    theta = math.acos(e / (2*math.sqrt(q)))
    print("    lambda = %+8.4f, |lambda| = %.4f, theta/pi = %.4f" %
          (e, abs(e), theta/math.pi))

print("\n  Sub-flip (8 modes, |lambda| < 2):")
for e in sub_flip:
    theta = math.acos(e / (2*math.sqrt(q)))
    print("    lambda = %+8.4f, |lambda| = %.4f, theta/pi = %.4f" %
          (e, abs(e), theta/math.pi))

# ═══════════════════════════════════════════════════════════════════════
# §5 TRACES AND SUMS OF THE TWO GROUPS
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 TRACES AND SUMS")
print("-" * 60)

sum_super = sum(super_flip)
sum_sub = sum(sub_flip)
sum2_super = sum(e**2 for e in super_flip)
sum2_sub = sum(e**2 for e in sub_flip)
prod_super = 1
for e in super_flip:
    prod_super *= e
prod_sub = 1
for e in sub_flip:
    prod_sub *= e

print("  Super-flip (4 modes):")
print("    sum = %.6f" % sum_super)
print("    sum of squares = %.6f" % sum2_super)
print("    product = %.6f" % prod_super)

print("\n  Sub-flip (8 modes):")
print("    sum = %.6f" % sum_sub)
print("    sum of squares = %.6f" % sum2_sub)
print("    product = %.6f" % prod_sub)

print("\n  Full orbit-b:")
print("    sum = %.6f (should be sigma_1 - 3 - (1/phi - phi) = 4 - 3 - (-1) = 2)" %
      (sum_super + sum_sub))
orb_b_sum_expected = 4 - 3 - (inv_phi - phi_val)  # trace - Eisenstein - orbit-a sum
print("    expected = %.6f" % orb_b_sum_expected)

# Check: sum of squares
print("    sum of squares = %.6f (should be sigma_2 - 9 - (1/phi^2 + phi^2) = 50 - 9 - (phi^2 + 1/phi^2))" %
      (sum2_super + sum2_sub))
phi2 = phi_val**2
inv_phi2 = 1/phi_val**2
orb_b_sum2_expected = 50 - 9 - (phi2 + inv_phi2)
print("    expected = %.6f" % orb_b_sum2_expected)

# ═══════════════════════════════════════════════════════════════════════
# §6 IS THE SPLIT 167-EXCLUSIVE?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 IS THE 4+8 SPLIT AT |lambda|=q 167-EXCLUSIVE?")
print("-" * 60)

# Among the cascade and particle primes, does only 167 give exactly 4 above q?
exclusive = True
for p in [23, 67, 107, 197, 263, 349]:
    try:
        Bp = BrandtModule(p).hecke_matrix(2)
        ep = [float(e) for e in Bp.eigenvalues()]
        # all cuspidal
        cusp = [e for e in ep if abs(e - 3.0) > 0.01]
        above = sum(1 for e in cusp if abs(e) > q)
        if above == 4:
            print("  p = %d ALSO has 4 cuspidal eigenvalues above q!" % p)
            exclusive = False
    except:
        pass

if exclusive:
    print("  The 4+8 cuspidal split at |lambda|=q is 167-EXCLUSIVE")
    print("  among the cascade and particle primes.")
else:
    print("  Not exclusive to 167.")

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
