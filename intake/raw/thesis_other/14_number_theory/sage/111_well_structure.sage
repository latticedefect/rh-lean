"""
111_well_structure.sage
The tension well: W(theta) = log|2cos(theta)-2| + (H-1)*log|2cos(theta)-1|

Test:
1. Is the pi/2 crossing universal across levels?
2. How does the well depth scale with H?
3. What does the well shape tell us about the Riemann zeros?

OUTPUT: data only.
"""

from sage.all import *
import numpy as np

thetas = np.linspace(0.001, np.pi - 0.001, 10000)

print("=" * 72)
print(" THE TENSION WELL ACROSS LEVELS")
print("=" * 72)

# §1: W(theta) = log|2cos(theta)-2| + (H-1)*log|2cos(theta)-1|
# Zero crossing: |2cos(theta)-2| * |2cos(theta)-1|^{H-1} = 1
# At theta = pi/2: |0-2| * |0-1|^{H-1} = 2 * 1 = 2 > 1 => W > 0
# At theta near pi/3: |1-2| * |0|^{H-1} = 0 => W = -inf
# So the crossing is between pi/3 and pi/2.

print("\n§1 ZERO CROSSING ANGLE vs H")
print("-" * 60)

print(f"  {'H':>4s} {'crossing/pi':>12s} {'pi/2':>8s} {'diff from pi/2':>16s} {'well depth':>12s}")
print("  " + "-" * 56)

for H in [3, 6, 10, 15, 17, 23, 29, 42, 50, 80, 100, 200, 500]:
    W = np.log(np.abs(2*np.cos(thetas) - 2)) + (H-1)*np.log(np.abs(2*np.cos(thetas) - 1))

    # Find crossing
    crossing = None
    for k in range(len(W)-1):
        if W[k] < 0 and W[k+1] > 0:
            crossing = thetas[k] / np.pi
            break

    # Well depth (min W between 0 and pi/3)
    mask = (thetas > 0.01) & (thetas < np.pi/3 - 0.01)
    well_depth = np.min(W[mask]) if np.any(mask) else 0

    diff = crossing - 0.5 if crossing else 0
    print(f"  {H:>4d} {crossing:>12.6f} {0.5:>8.4f} {diff:>16.6f} {well_depth:>12.2f}")

# §2: The crossing angle has a FORMULA
print("\n\n§2 DERIVING THE CROSSING ANGLE")
print("-" * 60)

# W(theta) = 0 when |2cos(theta)-2| * |2cos(theta)-1|^{H-1} = 1
# Set x = 2*cos(theta). Then:
# |x-2| * |x-1|^{H-1} = 1
# For x in (-2, 1) (between cuspidal zero and Eisenstein zero on the other side):
# (2-x) * (1-x)^{H-1} = 1
# At x = 0 (theta = pi/2): (2)(1)^{H-1} = 2 > 1
# At x = 1 - epsilon: (1+epsilon) * epsilon^{H-1} -> 0 < 1
# So crossing is between x = 0 and x = 1, i.e. between pi/3 and pi/2.

# Solve (2-x)(1-x)^{H-1} = 1 numerically
print(f"  Solving (2-x)(1-x)^(H-1) = 1 for x:")
print(f"  {'H':>4s} {'x*':>10s} {'theta*/pi':>12s} {'arccos(x*/2)/pi':>16s}")
print("  " + "-" * 46)

for H in [3, 6, 10, 15, 17, 23, 29, 42, 80, 200, 500, 1000]:
    # Binary search for x in (0, 1)
    lo, hi = 0.001, 0.999
    for _ in range(100):
        mid = (lo + hi) / 2
        val = (2 - mid) * (1 - mid)**(H-1)
        if val > 1:
            lo = mid
        else:
            hi = mid
    x_star = (lo + hi) / 2
    theta_star = np.arccos(x_star / 2)
    print(f"  {H:>4d} {x_star:>10.6f} {theta_star/np.pi:>12.6f} {np.arccos(x_star/2)/np.pi:>16.6f}")

# §3: Large H limit of the crossing
print("\n\n§3 LARGE H LIMIT")
print("-" * 60)

# As H -> infinity: (1-x)^{H-1} -> 0 unless x -> 0.
# So x* -> 0, theta* -> pi/2.
# More precisely: (2-x)(1-x)^{H-1} = 1
# For small x: 2*(1-x)^{H-1} ~ 1, so (1-x)^{H-1} ~ 1/2
# (H-1)*ln(1-x) ~ -ln(2), so x ~ ln(2)/(H-1)
# theta* ~ arccos(ln(2)/(2(H-1))) -> arccos(0) = pi/2

print(f"  As H -> infinity: x* ~ ln(2)/(H-1), theta* -> pi/2")
print(f"  {'H':>6s} {'x*':>10s} {'ln2/(H-1)':>12s} {'ratio':>8s}")
print("  " + "-" * 40)

for H in [10, 20, 50, 100, 200, 500, 1000]:
    lo, hi = 0.001, 0.999
    for _ in range(100):
        mid = (lo + hi) / 2
        val = (2 - mid) * (1 - mid)**(H-1)
        if val > 1:
            lo = mid
        else:
            hi = mid
    x_star = (lo + hi) / 2
    pred = np.log(2) / (H - 1)
    ratio = x_star / pred if pred > 0 else 0
    print(f"  {H:>6d} {x_star:>10.6f} {pred:>12.6f} {ratio:>8.4f}")

# §4: The well depth scales as H
print("\n\n§4 WELL DEPTH vs H")
print("-" * 60)

# At theta = pi/3: W = log|2*(1/2)-2| + (H-1)*log|2*(1/2)-1| = log(1) + (H-1)*log(0) = -inf
# The minimum of W (excluding the singularity) occurs just off pi/3.
# The well depth at a fixed angle (say theta = pi/4) scales linearly with H:
# W(pi/4) = log|sqrt(2)-2| + (H-1)*log|sqrt(2)-1|
#          = log(0.586) + (H-1)*log(0.414)
#          = -0.534 + (H-1)*(-0.882)
#          ~ -0.882*H for large H

theta_quarter = np.pi / 4
x_quarter = 2 * np.cos(theta_quarter)  # sqrt(2)
log_eis = np.log(abs(x_quarter - 2))
log_cusp_per = np.log(abs(x_quarter - 1))

print(f"  At theta = pi/4: x = sqrt(2) = {x_quarter:.6f}")
print(f"  log|x-2| = {log_eis:.6f} (Eisenstein)")
print(f"  log|x-1| = {log_cusp_per:.6f} (per cuspidal mode)")
print(f"  W(pi/4) = {log_eis:.4f} + (H-1)*({log_cusp_per:.4f})")
print(f"  Slope: {log_cusp_per:.6f} per mode")
print()

print(f"  {'H':>4s} {'W(pi/4)':>10s} {'slope*H':>10s} {'ratio':>8s}")
print("  " + "-" * 36)

for H in [3, 10, 15, 50, 100, 500]:
    W_val = log_eis + (H-1) * log_cusp_per
    pred = log_cusp_per * H
    ratio = W_val / pred if abs(pred) > 0.01 else 0
    print(f"  {H:>4d} {W_val:>10.4f} {pred:>10.4f} {ratio:>8.4f}")

# §5: At ACTUAL eigenvalues (not q=1 limit) at level 167
print("\n\n§5 THE WELL AT LEVEL 167 WITH ACTUAL q=2 EIGENVALUES")
print("-" * 60)

BM = BrandtModule(167)
B2 = BM.hecke_matrix(2)
B = np.array(matrix(ZZ, 15, 15, lambda i,j: B2[i,j]), dtype=float)
evs = sorted(np.linalg.eigvalsh(B).tolist(), reverse=True)

sq = np.sqrt(2.0)
W_actual = np.zeros(len(thetas))
for k, theta in enumerate(thetas):
    for lam in evs:
        alpha = lam / sq
        W_actual[k] += np.log(abs(2*np.cos(theta) - alpha))

# Find crossings
crossings = []
for k in range(len(W_actual)-1):
    if W_actual[k] * W_actual[k+1] < 0:
        crossings.append(thetas[k] / np.pi)

print(f"  Zero crossings at q=2, level 167: {len(crossings)}")
for c in crossings:
    print(f"    theta/pi = {c:.6f}")

# Min and max
idx_min = np.argmin(W_actual)
idx_max = np.argmax(W_actual)
print(f"  Min W = {W_actual[idx_min]:.4f} at theta/pi = {thetas[idx_min]/np.pi:.4f}")
print(f"  Max W = {W_actual[idx_max]:.4f} at theta/pi = {thetas[idx_max]/np.pi:.4f}")

# Compare with the Riemann zeros' angles
# Under u = 2^{-s}, theta = t*log(2) on the critical circle
# First few Riemann zeros: t = 14.135, 21.022, 25.011, 30.425, 32.935
print(f"\n  Riemann zero angles on the critical circle (u = 2^(-s), theta = t*log(2) mod 2pi):")
riemann_zeros = [14.1347, 21.0220, 25.0109, 30.4249, 32.9351, 37.5862, 40.9187, 43.3271, 48.0052, 49.7738]
log2 = np.log(2)
for t in riemann_zeros:
    theta_rz = (t * log2) % (2 * np.pi)
    if theta_rz > np.pi:
        theta_rz = 2*np.pi - theta_rz
    print(f"    t = {t:.4f}: theta/pi = {theta_rz/np.pi:.6f}, W(theta) = {np.interp(theta_rz, thetas, W_actual):.4f}")
