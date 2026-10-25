# =============================================================================
# 70_riemann_zero_fibonacci_shift.sage
# Test: N(F_k/(2π)) ≈ F_{k-7} — does the Riemann zero counting function
# at Fibonacci heights equal the Fibonacci number shifted by b = 7?
#
# The claim: the number of Riemann zeta zeros up to height T = F_k/(2π)
# is approximately the Fibonacci number F_{k-7}, with the shift 7 = b
# being the frustration count.
#
# KEY TEST: At k=14, F_14 = 377, T = 377/(2π) = 60.0, N(60) should = 13 = F_7.
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

RF = RealField(100)
PI = RF(pi)

print("=" * 72)
print(" RIEMANN ZERO COUNTING AT FIBONACCI HEIGHTS")
print(" Test: N(F_k / (2*pi)) = F_{k-7} ?")
print("=" * 72)

# Fibonacci sequence
fib = [0, 1]
for i in range(2, 25):
    fib.append(fib[-1] + fib[-2])

print("\n  Fibonacci sequence: " + str(fib[:16]))

# ═══════════════════════════════════════════════════════════════════════
# §1 THE SMOOTH ZERO-COUNTING FORMULA
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 SMOOTH RIEMANN ZERO-COUNTING FORMULA")
print("-" * 60)

# N(T) ≈ (T/(2π)) ln(T/(2πe)) + 7/8
# This is the Riemann-von Mangoldt formula
def N_smooth(T):
    """Smooth approximation to the number of zeros up to height T."""
    if T <= 0:
        return 0
    T_rf = RF(T)
    return float(T_rf/(2*PI) * (T_rf/(2*PI*RF(1).exp())).log() + RF(7)/8)

print("\n  N(T) ≈ (T/2π) ln(T/2πe) + 7/8")
print("  Note: the 7/8 correction term contains b/rank(E8) = 7/8 = b/rank")
print()

# ═══════════════════════════════════════════════════════════════════════
# §2 TEST AT EACH FIBONACCI HEIGHT
# ═══════════════════════════════════════════════════════════════════════
print("§2 N(F_k/(2π)) vs F_{k-7}")
print("-" * 60)

print("\n  %4s  %8s  %10s  %10s  %8s  %8s  %8s" % (
    "k", "F_k", "T=F_k/2π", "N_smooth", "F_{k-7}", "diff", "match"))
print("  " + "-" * 70)

b = 7  # the shift = frustration count

for k in range(8, 20):
    Fk = fib[k]
    T = float(RF(Fk) / (2*PI))
    N = N_smooth(T)

    if k >= b:
        Fk_shifted = fib[k - b]
    else:
        Fk_shifted = 0

    diff = N - Fk_shifted
    match = "YES" if abs(diff) < 1.0 else ("close" if abs(diff) < 3.0 else "no")

    print("  %4d  %8d  %10.2f  %10.2f  %8d  %8.2f  %8s" % (
        k, Fk, T, N, Fk_shifted, diff, match))

# ═══════════════════════════════════════════════════════════════════════
# §3 THE ACTUAL RIEMANN ZEROS (computed)
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 ACTUAL RIEMANN ZEROS (first 30)")
print("-" * 60)

# Use lcalc or mpmath to get actual zeros
# Sage has zeta_zeros()
try:
    zeros = [float(z) for z in zeta_zeros(30)]
    print("  First 30 zeros computed via Sage zeta_zeros()")
    for i, z in enumerate(zeros):
        print("    zero %2d: t = %.6f" % (i+1, z))

    # Count zeros up to each Fibonacci height
    print("\n  ACTUAL zero counts at Fibonacci heights:")
    print("\n  %4s  %8s  %10s  %10s  %8s  %8s  %8s" % (
        "k", "F_k", "T=F_k/2π", "N_actual", "F_{k-7}", "diff", "match"))
    print("  " + "-" * 70)

    for k in range(8, 18):
        Fk = fib[k]
        T = float(RF(Fk) / (2*PI))
        N_actual = sum(1 for z in zeros if z <= T)

        if k >= b:
            Fk_shifted = fib[k - b]
        else:
            Fk_shifted = 0

        diff = N_actual - Fk_shifted
        match = "EXACT" if diff == 0 else ("off by %d" % abs(diff))

        print("  %4d  %8d  %10.2f  %10d  %8d  %8d  %8s" % (
            k, Fk, T, N_actual, Fk_shifted, diff, match))

except Exception as e:
    print("  zeta_zeros() not available: " + str(e))
    print("  Using known zeros from tables instead:")

    known_zeros = [
        14.134725, 21.022040, 25.010858, 30.424876, 32.935062,
        37.586178, 40.918719, 43.327073, 48.005151, 49.773832,
        52.970321, 56.446248, 59.347044, 60.831779, 65.112544,
        67.079811, 69.546402, 72.067158, 75.704691, 77.144840,
        79.337375, 82.910381, 84.735493, 87.425275, 88.809111,
        92.491899, 94.651344, 95.870634, 98.831194, 101.317851,
    ]

    print("\n  ACTUAL zero counts at Fibonacci heights (from tables):")
    print("\n  %4s  %8s  %10s  %10s  %8s  %8s  %8s" % (
        "k", "F_k", "T=F_k/2π", "N_actual", "F_{k-7}", "diff", "match"))
    print("  " + "-" * 70)

    for k in range(8, 18):
        Fk = fib[k]
        T = float(RF(Fk) / (2*PI))
        N_actual = sum(1 for z in known_zeros if z <= T)

        if k >= b:
            Fk_shifted = fib[k - b]
        else:
            Fk_shifted = 0

        diff = N_actual - Fk_shifted
        match = "EXACT" if diff == 0 else ("off by %d" % abs(diff))

        print("  %4d  %8d  %10.2f  %10d  %8d  %8d  %8s" % (
            k, Fk, T, N_actual, Fk_shifted, diff, match))

# ═══════════════════════════════════════════════════════════════════════
# §4 THE 7/8 IN THE VON MANGOLDT FORMULA
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 THE 7/8 IN THE VON MANGOLDT FORMULA")
print("-" * 60)

print("  The Riemann-von Mangoldt formula: N(T) = (T/2π)ln(T/2πe) + 7/8 + S(T)")
print("  The correction 7/8 = b/rank(E8) = frustration/lattice-rank")
print()
print("  Is this the SAME 7 as the frustration b = 7?")
print("  The 7/8 comes from the argument of Γ(s/2) at s = 1/2 + iT,")
print("  via Stirling's approximation. In the standard derivation,")
print("  7/8 = 1 - 1/8 where the 1/8 corrects for the pole at s=1.")
print()
print("  The framework reading: 7/8 = b/rank(E8).")
print("  The frustration b = 7 modes that can't close,")
print("  measured against the rank(E8) = 8 lattice dimensions.")
print("  The Riemann zero counting correction IS the frustration-to-rank ratio.")

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
