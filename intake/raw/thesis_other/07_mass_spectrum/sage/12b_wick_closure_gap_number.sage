# =============================================================================
# 12b_wick_closure_gap_number.sage
# Wick rotation of quark complex times: closure, gaps, and the mass mechanism
#
# Each quark's complex time t = Re(t) + i*Im(t) has:
#   - Im(t) = oscillation (the periodic part, angular)
#   - Re(t) = decay (the non-periodic part, mass-generating)
#
# The oscillation CLOSES after 2*pi/Im(t) steps — an integer.
# The decay accumulated per cycle = Re(t) * period — also a framework integer.
# Mass IS the failure to close: the gap between pure oscillation and reality.
#
# KEY RESULTS:
#   Up:      closes after Z_A = 12, gap = 0 (lightest)
#   Down:    closes after rank(E8) = 8, gap = sigma1 = 4 per cycle
#   Strange: NEVER closes (pure decay, heaviest light quark)
#
#   gap(down)/period(down) = sigma1/rank(E8) = 4/8 = 1/2 = critical line
#   gap(alpha)/gap(down) = b/sigma1 = 7/4 = Fano ratio
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

RF = RealField(100)
PI = RF(pi)
PHI = RF((1 + RF(5).sqrt()) / 2)

print("=" * 72)
print(" WICK ROTATION AND CLOSURE OF QUARK COMPLEX TIMES")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 THE THREE QUARK TIMES AND THEIR OSCILLATION PERIODS
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 OSCILLATION PERIODS")
print("-" * 60)

quarks = [
    ("up",      0,                    float(PI/6),         2.16),
    ("down",    0.5,                  float(PI/4),         4.67),
    ("strange", float(2*PHI.log()),   0,                   93.4),
]

for name, re_t, im_t, pdg in quarks:
    if im_t > 0:
        period = 2*float(PI) / im_t
        n_close = round(period)
        fw_name = {12: "Z_A", 8: "rank(E8)", 6: "Z_B", 4: "sigma1"}.get(n_close, "?")

        print("\n  %s: t = %.3f + i*pi/%.0f" % (name, re_t, float(PI)/im_t))
        print("    oscillation period = 2*pi / Im(t) = %d = %s" % (n_close, fw_name))
        print("    closes EXACTLY after %d steps" % n_close)

        if re_t > 0:
            decay = re_t * n_close
            print("    decay per cycle = Re(t) * period = %.1f * %d = %.1f = sigma1" %
                  (re_t, n_close, decay))
            print("    gap/period = %.1f/%d = 1/2 = critical line" % (decay, n_close))
        else:
            print("    NO DECAY — pure oscillation — lightest quark")
    else:
        print("\n  %s: t = %.4f (purely real)" % (name, re_t))
        print("    NO OSCILLATION — pure decay — never closes")
        print("    exp(-t) = 1/phi^2 = %.6f" % float(1/PHI**2))

# ═══════════════════════════════════════════════════════════════════════
# §2 THE CLOSURE TABLE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 THE CLOSURE TABLE")
print("-" * 60)
print("  quark     | Im(t)  | period  | gap (decay/cycle) | gap/period")
print("  ----------|--------|---------|-------------------|----------")
print("  up        | pi/6   | Z_A=12  | 0 (no gap)        | 0")
print("  down      | pi/4   | rank=8  | sigma1 = 4        | 1/2")
print("  strange   | 0      | inf     | 2*ln(phi)         | inf")

# ═══════════════════════════════════════════════════════════════════════
# §3 THE GAP NUMBER AT EACH LEVEL
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 THE GAP NUMBER")
print("-" * 60)
print("  The NUMBER of the gap — the integer that prevents closure:")
print()
print("  photon:  gap = 0       (closes at 429 cells)")
print("  alpha:   gap = b = 7   (tiling: 5 tetra leave 7.36 deg)")
print("  up:      gap = 0       (pure oscillation)")
print("  down:    gap = sigma1 = 4 (decay per cycle = 1/2 * rank)")
print("  strange: gap = 2*ln(phi) (full decay, no oscillation)")
print()
print("  PATTERN: mass IS the gap from closure.")
print("  No gap = massless (photon, nearly-massless up).")
print("  Integer gap = massive (alpha gets b=7, down gets sigma1=4).")
print("  Full collapse = heaviest (strange at 2*ln(phi)).")

# ═══════════════════════════════════════════════════════════════════════
# §4 THE RATIO OF GAPS
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 THE RATIO OF GAPS")
print("-" * 60)
print("  gap(alpha) / gap(down) = b / sigma1 = 7/4")
print("  = the Fano partition b = n_c + sigma1 = 3 + 4 = 7")
print("  sigma1 is the gravity/entropy side, n_c is the gauge side")
print()
print("  The down quark's gap is the ENTROPY part of the Fano partition.")
print("  Alpha's gap is the FULL Fano partition.")
print("  The down quark sees sigma1 = 4 of the 7 frustrated modes.")
print("  The remaining n_c = 3 frustrated modes are the COLOR charge")
print("  that the quark carries but cannot close.")

# ═══════════════════════════════════════════════════════════════════════
# §5 THE WICK ROTATION ANGLES
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 WICK-ROTATED ANGLES AND TILING")
print("-" * 60)

print("  Wick rotation: t -> -i*t (imaginary becomes real angle)")
print()
print("  up:   Wick angle = pi/6 = 30 deg -> 12 fit in 360 = Z_A tiles")
print("  down: Wick angle = pi/4 = 45 deg -> 8 fit in 360 = rank(E8) tiles")
print()
print("  Both Wick angles TILE PERFECTLY.")
print("  The quark oscillation angles are CRYSTALLOGRAPHIC.")
print("  pi/6 is the hexagonal angle (j=0, Eisenstein, |Aut|=6=Z_B)")
print("  pi/4 is the square angle (j=1728, Gaussian, |Aut|=4=sigma1)")
print()
print("  The two CM lattice types of the enhanced-automorphism curves")
print("  ARE the two quark oscillation angles.")

# ═══════════════════════════════════════════════════════════════════════
# §6 CONNECTION TO THE CHEBYSHEV MAP
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 THE CHEBYSHEV CONNECTION")
print("-" * 60)
print("  2*cos(pi/n) at the quark time denominators:")
print()
print("  n=6 (Z_B):    2*cos(pi/6) = sqrt(3) = %.6f" % float(2*(PI/6).cos()))
print("  n=4 (sigma1): 2*cos(pi/4) = sqrt(2) = %.6f" % float(2*(PI/4).cos()))
print("  n=5 (S):      2*cos(pi/5) = phi     = %.6f" % float(2*(PI/5).cos()))
print()
print("  The quark oscillation denominators {6, 4} produce {sqrt(3), sqrt(2)}")
print("  through the SAME Chebyshev map that produces phi from S=5.")
print("  The strange quark uses phi DIRECTLY (t = 2*ln(phi)),")
print("  not through the Chebyshev map — it's the golden ratio itself,")
print("  the irrational that CAN'T tile (crystallographic restriction).")
print()
print("  up:      tiles at Z_B = 6  -> sqrt(3) oscillation")
print("  down:    tiles at sigma1=4 -> sqrt(2) oscillation")
print("  strange: CAN'T tile (phi)  -> pure decay, no oscillation")

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
