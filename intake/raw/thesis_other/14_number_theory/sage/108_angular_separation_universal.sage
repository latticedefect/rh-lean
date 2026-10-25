"""
108_angular_separation_universal.sage
Test: is the pi/3 angular separation between the photon and the
Ihara determinant minimum UNIVERSAL across all primes?

At level 167, q -> 1: min|det| occurs at theta ~ pi/3 (0.333*pi).
The photon is at theta = 0. The angular gap = pi/3 = 60 deg.

If this holds at every level, it's a geometric invariant of the
Fano plane / triangle packing, not a level-specific accident.

Test at every prime 11 <= p <= 1000.

OUTPUT: data only.
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" ANGULAR SEPARATION: PHOTON vs IHARA MINIMUM")
print("=" * 72)

# At each level p, interpolate the spectrum to q -> 1 and find
# the angle where min|det| occurs on the critical circle.

print("\n§1 MIN|DET| ANGLE AT q = 1.05 ACROSS ALL PRIMES")
print("-" * 60)

q_test = 1.05
sq = np.sqrt(q_test)

print(f"  q = {q_test}, gap = {(sq-1)**2:.6f}")
print(f"  {'p':>5s} {'H':>4s} {'min_theta/pi':>14s} {'|pi/3 - theta|':>16s} {'min_log_det':>14s}")
print("  " + "-" * 58)

angles = []
all_primes_list = [p for p in primes(11, 1000)]

for p in all_primes_list:
    try:
        BM = BrandtModule(p)
        nn = BM.dimension()
        if nn < 3:
            continue

        B2 = BM.hecke_matrix(2)
        B2_mat = np.array(matrix(ZZ, nn, nn, lambda i,j: B2[i,j]), dtype=float)
        evs = sorted(np.linalg.eigvalsh(B2_mat), reverse=True)

        # Interpolate to q_test: a_q(f) ~ 1 + (a_2(f) - 1)*(q_test - 1)
        evs_interp = [1 + (e - 1) * (q_test - 1) for e in evs]

        # Find theta where |det| is minimized on the critical circle
        min_log = 1e10
        min_theta = 0
        for theta in np.linspace(0.01, np.pi - 0.01, 500):
            lp = 0
            for lam in evs_interp:
                u = np.exp(-1j * theta) / sq
                P = 1 - lam * u + q_test * u**2
                lp += np.log(abs(P))
            if lp < min_log:
                min_log = lp
                min_theta = theta

        angles.append((int(p), nn, min_theta, min_log))

        if p in [23, 67, 107, 167, 197, 263, 349] or len(angles) % 30 == 0:
            marker = "*" if p in [23, 67, 107, 167, 197, 263, 349] else " "
            dev = abs(np.pi/3 - min_theta)
            print(f"  {int(p):>4d}{marker} {nn:>4d} {min_theta/np.pi:>14.4f} {dev/np.pi:>16.4f} {min_log:>14.2f}")
    except:
        pass

# Summary statistics
if angles:
    thetas = [t for _, _, t, _ in angles]
    mean_theta = np.mean(thetas)
    std_theta = np.std(thetas)
    near_pi3 = sum(1 for t in thetas if abs(t - np.pi/3) < 0.1)

    print(f"\n  Total primes tested: {len(angles)}")
    print(f"  Mean min_theta / pi: {mean_theta/np.pi:.4f}")
    print(f"  Std min_theta / pi:  {std_theta/np.pi:.4f}")
    print(f"  Within 0.1 of pi/3:  {near_pi3}/{len(angles)} = {float(100*near_pi3/len(angles)):.1f}%")
    print(f"  pi/3 / pi = {(np.pi/3)/np.pi:.4f}")

# §2: Same test at q = 1.5 (further from 1)
print("\n\n§2 MIN|DET| ANGLE AT q = 1.5 ACROSS ALL PRIMES")
print("-" * 60)

q_test2 = 1.5
sq2 = np.sqrt(q_test2)

angles2 = []
for p in all_primes_list:
    try:
        BM = BrandtModule(p)
        nn = BM.dimension()
        if nn < 3:
            continue

        B2 = BM.hecke_matrix(2)
        B2_mat = np.array(matrix(ZZ, nn, nn, lambda i,j: B2[i,j]), dtype=float)
        evs = sorted(np.linalg.eigvalsh(B2_mat), reverse=True)

        evs_interp = [1 + (e - 1) * (q_test2 - 1) for e in evs]

        min_log = 1e10
        min_theta = 0
        for theta in np.linspace(0.01, np.pi - 0.01, 500):
            lp = 0
            for lam in evs_interp:
                u = np.exp(-1j * theta) / sq2
                P = 1 - lam * u + q_test2 * u**2
                lp += np.log(abs(P))
            if lp < min_log:
                min_log = lp
                min_theta = theta

        angles2.append((int(p), nn, min_theta, min_log))
    except:
        pass

if angles2:
    thetas2 = [t for _, _, t, _ in angles2]
    mean2 = np.mean(thetas2)
    std2 = np.std(thetas2)
    print(f"  Total: {len(angles2)}, mean theta/pi = {mean2/np.pi:.4f}, std = {std2/np.pi:.4f}")

# §3: At actual q = 2 (no interpolation needed)
print("\n\n§3 MIN|DET| ANGLE AT q = 2 (EXACT HECKE, NO INTERPOLATION)")
print("-" * 60)

angles3 = []
for p in all_primes_list:
    try:
        BM = BrandtModule(p)
        nn = BM.dimension()
        if nn < 3:
            continue

        B2 = BM.hecke_matrix(2)
        B2_mat = np.array(matrix(ZZ, nn, nn, lambda i,j: B2[i,j]), dtype=float)
        evs = sorted(np.linalg.eigvalsh(B2_mat), reverse=True)

        sq3 = np.sqrt(2)
        min_log = 1e10
        min_theta = 0
        for theta in np.linspace(0.01, np.pi - 0.01, 500):
            lp = 0
            for lam in evs:
                u = np.exp(-1j * theta) / sq3
                P = 1 - lam * u + 2 * u**2
                lp += np.log(abs(P))
            if lp < min_log:
                min_log = lp
                min_theta = theta

        angles3.append((int(p), nn, min_theta, min_log))

        if p in [23, 67, 107, 167, 197, 263, 349]:
            marker = "*"
            print(f"  {int(p):>4d}{marker} {nn:>4d} min_theta/pi = {min_theta/np.pi:.4f}, log|det|_min = {min_log:.2f}")
    except:
        pass

if angles3:
    thetas3 = [t for _, _, t, _ in angles3]
    mean3 = np.mean(thetas3)
    std3 = np.std(thetas3)
    print(f"\n  Total: {len(angles3)}, mean theta/pi = {mean3/np.pi:.4f}, std = {std3/np.pi:.4f}")

# §4: Distribution of min_theta at q = 1.05
print("\n\n§4 HISTOGRAM OF MIN_THETA AT q = 1.05")
print("-" * 60)

if angles:
    bins_edges = np.linspace(0, np.pi, 13)
    hist, _ = np.histogram(thetas, bins=bins_edges)
    for i in range(len(hist)):
        lo = bins_edges[i] / np.pi
        hi = bins_edges[i+1] / np.pi
        bar = "#" * hist[i]
        pi3_marker = " <-- pi/3" if lo < 1/3 < hi else ""
        print(f"  [{lo:.2f}, {hi:.2f})*pi: {hist[i]:>3d} {bar}{pi3_marker}")

# §5: The angle as a function of H (dimension)
print("\n\n§5 MIN_THETA vs H (DIMENSION) AT q = 1.05")
print("-" * 60)

if angles:
    # Bin by H
    for h_lo, h_hi in [(2,5), (5,10), (10,20), (20,40), (40,60), (60,90)]:
        bin_angles = [t for _, h, t, _ in angles if h_lo <= h < h_hi]
        if bin_angles:
            m = np.mean(bin_angles) / np.pi
            s = np.std(bin_angles) / np.pi
            print(f"  H in [{h_lo:>2d}, {h_hi:>2d}): n = {len(bin_angles):>3d}, mean theta/pi = {m:.4f} +/- {s:.4f}")
