# =============================================================================
# 08_tiling_frustration_hierarchy.sage
# The tiling frustration hierarchy: angular gaps from simplex non-tiling
# across cascade primes and Hecke levels
#
# The dihedral angle of the n-simplex is arccos(1/n).
# At n = n_c = 3 (the tetrahedron), this is arccos(1/3) = 70.53°.
# Five tetrahedra around an edge: 5 × 70.53° = 352.66°, gap = 7.36° ≈ b.
# This gap IS the crystallographic restriction — tetrahedra can't tile 3D.
#
# Questions:
# 1. What are the Hashimoto discriminants (the spectral frustration) at
#    each CASCADE PRIME p ∈ {23, 67, 107, 167}?
# 2. Do they correspond to simplex tiling gaps at different dimensions?
# 3. How does the Hashimoto frustration at each Hecke level q relate to
#    the simplex dihedral gap at dimension d(q)?
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

RF = RealField(200)
PI = RF(pi)

print("=" * 72)
print(" TILING FRUSTRATION HIERARCHY")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 SIMPLEX DIHEDRAL ANGLES AND TILING GAPS
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 SIMPLEX DIHEDRAL ANGLES AND TILING GAPS")
print("-" * 72)
print("  The n-simplex has dihedral angle arccos(1/n).")
print("  floor(2*pi / dihedral) simplices fit around an edge.")
print("  The GAP is 2*pi - floor(...) * dihedral.\n")

print("  %4s  %12s  %8s  %6s  %12s  %12s" % ("n", "dihedral", "deg", "fit", "gap (rad)", "gap (deg)"))
print("  " + "-" * 65)

simplex_gaps = {}
for n in [2, 3, 4, 5, 6, 7, 8, 11, 12]:
    dihedral = RF(1/n).arccos()
    deg = float(dihedral * 180 / PI)
    fit = int(float(2*PI / dihedral))
    gap = float(2*PI - fit * dihedral)
    gap_deg = gap * 180 / float(PI)
    simplex_gaps[n] = (fit, gap, gap_deg)

    fw_id = ""
    if n == 2: fw_id = "  [triangle: TILES PERFECTLY]"
    elif n == 3: fw_id = "  [tetrahedron: gap ~ b = 7]"
    elif n == 4: fw_id = "  [4-simplex]"
    elif n == 5: fw_id = "  [5-simplex: gap > pi/2]"

    print("  %4d  %12.6f  %8.4f  %6d  %12.6f  %12.4f%s" %
          (n, float(dihedral), deg, fit, gap, gap_deg, fw_id))

# ═══════════════════════════════════════════════════════════════════════
# §2 THE TETRAHEDRAL GAP AND THE FRUSTRATION b = 7
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 THE TETRAHEDRAL GAP")
print("-" * 72)

tet_dihedral = RF(QQ(1)/3).arccos()
tet_gap = 2*PI - 5 * tet_dihedral  # 5 tetrahedra around an edge
tet_gap_deg = float(tet_gap * 180 / PI)

print("  Tetrahedral dihedral = arccos(1/3) = arccos(1/n_c)")
print("  = " + str(float(tet_dihedral * 180 / PI)) + " deg")
print("  5 tetrahedra: 5 * " + str(float(tet_dihedral * 180 / PI)) + " = " + str(float(5 * tet_dihedral * 180 / PI)) + " deg")
print("  Gap = 360 - " + str(float(5 * tet_dihedral * 180 / PI)) + " = " + str(tet_gap_deg) + " deg")
print()
print("  b = 7 (the frustration count)")
print("  Gap in degrees: " + str(tet_gap_deg) + " ≈ 7.356")
print("  Gap / b: " + str(tet_gap_deg / 7))
print()

# The gap in radians / pi
print("  Gap / pi = " + str(float(tet_gap / PI)))
print("  Gap / (pi/S) = " + str(float(tet_gap / (PI/5))))
print("  Gap * Z_A / pi = " + str(float(tet_gap * 12 / PI)))
print()

# The RATIO of gap to dihedral
print("  Gap / dihedral = " + str(float(tet_gap / tet_dihedral)))
print("  This is the FRACTIONAL frustration per simplex face")

# ═══════════════════════════════════════════════════════════════════════
# §3 HASHIMOTO DISCRIMINANTS AT EACH CASCADE PRIME
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 HASHIMOTO DISCRIMINANTS ACROSS THE CASCADE")
print("-" * 72)

# At each cascade prime p, compute B_2(p) and find the orbit-a trace and discriminant
cascade_primes = [23, 67, 107, 167]
particle_primes = [197, 263, 349]

print("\n  Computing orbit-a structure at each prime...")

for p in cascade_primes + particle_primes:
    M = BrandtModule(p)
    B = M.hecke_matrix(2)
    dim = B.nrows()
    cp = B.charpoly()

    # Check if T^2+T-1 divides charpoly
    x = cp.parent().gen()
    golden = x^2 + x - 1
    has_golden = (cp % golden == 0)

    # Trace of B
    trace = int(B.trace())

    # Hashimoto discriminant at q=2
    # For the orbit-a, if golden divides, Tr(orbit-a) = -1
    # Otherwise we need the actual orbit-a trace
    if has_golden:
        oa_trace = -1
    else:
        oa_trace = "N/A (no golden)"

    if has_golden:
        delta = (-1)^2 - 4*2
        abs_delta = abs(delta)
    else:
        delta = "N/A"
        abs_delta = "N/A"

    role = {23: "seed", 67: "spacetime", 107: "electron depth",
            167: "vacuum", 197: "electron", 263: "muon", 349: "tau"}.get(p, "")

    print("\n  p = %d (%s):" % (p, role))
    print("    dim B_2(p) = %d" % dim)
    print("    Golden T^2+T-1 divides charpoly: %s" % has_golden)
    print("    Trace sigma_1 = %d" % trace)
    if has_golden:
        print("    Orbit-a trace = %d" % oa_trace)
        print("    Hashimoto Delta = %d^2 - 4*2 = %d" % (oa_trace, delta))
        print("    |Delta| = %d" % abs_delta)

        # sqrt(|Delta|)
        if ZZ(abs_delta).is_square():
            print("    sqrt(|Delta|) = %d  [RATIONAL]" % isqrt(abs_delta))
        else:
            print("    sqrt(|Delta|) = sqrt(%d)  [IRRATIONAL]" % abs_delta)

# ═══════════════════════════════════════════════════════════════════════
# §4 THE HASHIMOTO FRUSTRATION AT EACH HECKE LEVEL q (at p=167)
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 HASHIMOTO FRUSTRATION vs SIMPLEX TILING GAP")
print("-" * 72)

# For each q, |Delta(q)| = Tr^2 - 4q (using the actual traces)
hecke_data = [
    (2, -1, "EM", 8),
    (3, -1, "YM", 16),
    (5, -2, "weak", 24),
    (7, -5, "gravity", 32),
]

print("\n  %4s  %10s  %4s  %8s  %8s  %8s  %16s" % (
    "q", "force", "Tr", "|Delta|", "dim d", "simplex", "gap (deg)"))
print("  " + "-" * 72)

for q, tr, force, d in hecke_data:
    abs_delta = abs(tr^2 - 4*q)

    # Simplex at n = d/8 + 2? Or at n = q+1?
    # The framework's cascade: q=2 -> d=8, q=3 -> d=16, etc.
    # Simplex dimension for each force...
    # Actually try n = spins at each d: {3,7,11,15}
    spins = (d - 2) // 2
    if spins >= 2:
        dihedral_d = float(RF(QQ(1)/spins).arccos())
        fit_d = int(2*float(PI) / dihedral_d)
        gap_d = 2*float(PI) - fit_d * dihedral_d
        gap_deg_d = gap_d * 180 / float(PI)
    else:
        gap_deg_d = 0

    print("  %4d  %10s  %4d  %8d  %8d  %8s  %16.4f" % (
        q, force, tr, abs_delta, d, "n=%d" % spins, gap_deg_d))

# ═══════════════════════════════════════════════════════════════════════
# §5 THE KEY: cos^2 OF EACH ANGLE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 COS^2 COMPARISON TABLE")
print("-" * 72)
print("  Every angle in the framework has cos^2 = 1/(framework integer)")
print()

angles = [
    ("Magic angle (spin-[111])", "arccos(1/sqrt(3))", QQ(1)/3, "1/n_c"),
    ("Tet dihedral", "arccos(1/3)", QQ(1)/9, "1/n_c^2 = 1/h^v(F4)"),
    ("Hash phase q=2 (EM)", "arccos(1/2sqrt2)", QQ(1)/8, "1/rank(E8)"),
    ("Hash phase q=3 (YM)", "arccos(1/2sqrt3)", QQ(1)/12, "1/Z_A = Connes xi_0"),
    ("Hash phase q=5 (weak)", "arccos(1/sqrt5)", QQ(1)/5, "1/S = Kerr extremality"),
    ("Hash phase q=7 (grav)", "arccos(5/2sqrt7)", QQ(25)/28, "S^2/dim(SO8)"),
    ("Wick angle", "arctan(phi)", "(3-phi)/5", "Wick"),
    ("Color projection", "arccos(sqrt(2/3))", QQ(2)/3, "2/n_c"),
]

print("  %-28s  %-20s  %12s  %s" % ("Angle", "Formula", "cos^2", "= framework"))
print("  " + "-" * 80)
for name, formula, cos2, fw in angles:
    print("  %-28s  %-20s  %12s  %s" % (name, formula, str(cos2), fw))

# ═══════════════════════════════════════════════════════════════════════
# §6 THE SIMPLEX TILING GAP AS A FUNCTION OF n
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 SIMPLEX GAPS AT FRAMEWORK DIMENSIONS")
print("-" * 72)

print("\n  At each cascade spin count n ∈ {3, 7, 11}:")
for n in [3, 7, 11]:
    dihedral = RF(QQ(1)/n).arccos()
    fit = int(float(2*PI / dihedral))
    gap = float(2*PI - fit * dihedral)
    gap_deg = gap * 180 / float(PI)

    # How many simplices fit and what's left?
    # The gap in units of the dihedral
    frac = gap / float(dihedral)

    print("\n  n = %d (cascade %s):" % (n, {3: "d=8 spins", 7: "d=16 spins", 11: "d=24 spins"}[n]))
    print("    dihedral = arccos(1/%d) = %.4f deg" % (n, float(dihedral*180/PI)))
    print("    %d fit around edge, gap = %.4f deg = %.6f rad" % (fit, gap_deg, gap))
    print("    gap / pi = %.6f" % (gap / float(PI)))
    print("    gap / dihedral = %.6f (fractional waste)" % frac)
    print("    cos^2(dihedral) = 1/%d^2 = 1/%d" % (n, n^2))

    # At n=3: 5 fit, gap ≈ 7.36° ≈ b
    # At n=7: ? fit, gap ≈ ?
    # At n=11: ? fit, gap ≈ ?

print("\n\n" + "=" * 72)
print(" DONE")
print("=" * 72)
