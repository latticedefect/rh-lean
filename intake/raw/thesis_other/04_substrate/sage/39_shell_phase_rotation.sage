# =============================================================================
# 39_shell_phase_rotation.sage
# Test: do the 15 supersingular curves carry a phase rotation?
# Hypothesis: every 3 curves (n_c = 3), the phase rotates by pi.
# 15 curves / 3 per cycle = 5 = S cycles. Total phase = 5*pi.
#
# Compute: the Hashimoto phase of each of the 15 eigenvalues of B₂(167),
# sorted, and check for periodic structure with period n_c = 3.
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
import math

RF = RealField(60)
PHI = RF((1 + RF(5).sqrt()) / 2)

print("=" * 72)
print(" SHELL PHASE ROTATION: DOES THE PHASE CYCLE EVERY n_c = 3?")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 THE 15 EIGENVALUES AND THEIR HASHIMOTO PHASES
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 THE 15 EIGENVALUES AND HASHIMOTO PHASES")
print("-" * 60)

B = BrandtModule(167).hecke_matrix(2)
eigs = sorted([float(e) for e in B.eigenvalues()], reverse=True)

q = 2
sq_q = math.sqrt(q)

print("  %-4s  %-12s  %-12s  %-12s  %-12s" %
      ("#", "lambda", "lambda/(2√q)", "theta/pi", "theta (deg)"))
print("  " + "-" * 55)

phases = []
for i, lam in enumerate(eigs):
    cos_val = lam / (2 * sq_q)
    if abs(cos_val) > 1:
        theta = 0.0 if cos_val > 0 else math.pi
        note = " (Eisenstein, off circle)"
    else:
        theta = math.acos(cos_val)
        note = ""
    phases.append(theta)
    print("  %-4d  %+12.6f  %+12.6f  %12.6f  %12.2f%s" %
          (i, lam, cos_val, theta/math.pi, math.degrees(theta), note))

# ═══════════════════════════════════════════════════════════════════════
# §2 PHASE DIFFERENCES BETWEEN CONSECUTIVE EIGENVALUES
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 PHASE DIFFERENCES (consecutive)")
print("-" * 60)

print("  %-6s  %-12s  %-12s" % ("pair", "delta_theta", "delta/pi"))
print("  " + "-" * 35)

deltas = []
for i in range(len(phases)-1):
    d = phases[i+1] - phases[i]
    deltas.append(d)
    print("  %d→%d    %+12.6f  %+12.6f" % (i, i+1, d, d/math.pi))

print("\n  Total phase span: %.6f = %.6f * pi" %
      (phases[-1] - phases[0], (phases[-1] - phases[0])/math.pi))

# ═══════════════════════════════════════════════════════════════════════
# §3 PHASE DIFFERENCES EVERY n_c = 3 STEPS
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 PHASE ACCUMULATION EVERY n_c = 3 STEPS")
print("-" * 60)

print("  %-8s  %-12s  %-12s  %-12s" %
      ("group", "theta_start", "theta_end", "delta/pi"))
print("  " + "-" * 48)

for g in range(5):  # 15/3 = 5 groups
    start = g * 3
    end = min(start + 3, 15) - 1
    if end < len(phases) and start < len(phases):
        delta = phases[end] - phases[start]
        print("  %d-%d      %12.6f  %12.6f  %12.6f" %
              (start, end, phases[start]/math.pi, phases[end]/math.pi, delta/math.pi))

# ═══════════════════════════════════════════════════════════════════════
# §4 PHASE AT EVERY 3RD EIGENVALUE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 PHASES AT EVERY 3RD EIGENVALUE (shells 0, 3, 6, 9, 12)")
print("-" * 60)

print("  %-6s  %-12s  %-12s  %-12s" % ("index", "lambda", "theta/pi", "framework"))
print("  " + "-" * 45)

framework_labels = {
    0: "Eisenstein (photon)",
    3: "top orbit-b",
    6: "orbit-a (1/phi)",
    9: "near-zero mode",
    12: "orbit-a (-phi)",
}

for i in [0, 3, 6, 9, 12, 14]:
    label = framework_labels.get(i, "")
    print("  %-6d  %+12.6f  %12.6f  %s" %
          (i, eigs[i], phases[i]/math.pi, label))

# ═══════════════════════════════════════════════════════════════════════
# §5 THE CUMULATIVE PHASE AT EACH EIGENVALUE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 CUMULATIVE PHASE FROM THE PHOTON")
print("-" * 60)

# Phase from the Eisenstein (photon at theta ≈ 0)
photon_phase = phases[0]

print("  %-4s  %-12s  %-16s  %-12s" %
      ("#", "lambda", "cum_phase/pi", "nearest n/S"))
print("  " + "-" * 50)

for i, (lam, theta) in enumerate(zip(eigs, phases)):
    cum = theta - photon_phase
    nearest_frac = round(cum / math.pi * 5) / 5  # nearest k/S = k/5
    print("  %-4d  %+12.6f  %16.6f  %12.1f/5" %
          (i, lam, cum/math.pi, nearest_frac * 5))

# ═══════════════════════════════════════════════════════════════════════
# §6 THE KEY TEST: IS PHASE(n) ≈ n * pi/S FOR THE CUSPIDAL MODES?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 TEST: theta(n) = n * pi/S for cuspidal modes?")
print("-" * 60)

# Skip the Eisenstein (index 0). The 14 cuspidal modes should
# have phases theta_k for k = 1..14.
# Test: is theta_k ≈ k * pi / (some integer)?

cuspidal_phases = phases[1:]  # 14 phases
print("  14 cuspidal phases (in units of pi):")
for k, theta in enumerate(cuspidal_phases):
    ratio = theta / math.pi
    # Check if ratio ≈ k/N for small N
    print("    k=%2d: theta/pi = %.6f" % (k+1, ratio))

# Check spacing uniformity
if len(cuspidal_phases) >= 2:
    spacings = [cuspidal_phases[i+1] - cuspidal_phases[i]
                for i in range(len(cuspidal_phases)-1)]
    mean_spacing = sum(spacings) / len(spacings)
    max_dev = max(abs(s - mean_spacing) for s in spacings)

    print("\n  Mean spacing: %.6f = %.6f * pi" % (mean_spacing, mean_spacing/math.pi))
    print("  Max deviation from mean: %.6f = %.4f * mean" %
          (max_dev, max_dev/mean_spacing))
    print("  Total cuspidal span: %.6f * pi" % ((cuspidal_phases[-1] - cuspidal_phases[0])/math.pi))
    print("  Expected if uniform over pi: spacing = pi/13 = %.6f * pi" % (1.0/13))
    print("  Actual mean spacing: %.6f * pi" % (mean_spacing/math.pi))
    print("  pi/14 = %.6f * pi (if uniform over pi with 14 modes)" % (1.0/14))
    print("  pi/dim(G2) = pi/14 = %.6f" % (math.pi/14))

# ═══════════════════════════════════════════════════════════════════════
# §7 GROUP THE EIGENVALUES BY SIGN AND PHASE SECTOR
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§7 EIGENVALUES BY PHASE SECTOR (pi/3 sectors)")
print("-" * 60)

# Divide [0, pi] into sectors of pi/3 (the n_c = 3 color sectors)
for sector in range(3):
    lo = sector * math.pi / 3
    hi = (sector + 1) * math.pi / 3
    in_sector = [(i, eigs[i], phases[i]) for i in range(15)
                 if lo <= phases[i] < hi]
    print("  Sector %d [%.2f*pi, %.2f*pi): %d eigenvalues" %
          (sector, sector/3.0, (sector+1)/3.0, len(in_sector)))
    for i, lam, theta in in_sector:
        print("    #%d: lambda=%+.4f, theta=%.4f*pi" % (i, lam, theta/math.pi))

# The remaining ones in [2pi/3, pi]
lo = 2 * math.pi / 3
hi = math.pi + 0.01
in_sector = [(i, eigs[i], phases[i]) for i in range(15) if lo <= phases[i] <= hi]
print("  Sector 2 (cont) [%.2f*pi, pi]: %d eigenvalues" % (2/3.0, len(in_sector)))
for i, lam, theta in in_sector:
    print("    #%d: lambda=%+.4f, theta=%.4f*pi" % (i, lam, theta/math.pi))

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
