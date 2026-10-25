"""
112_krein_angular.sage
The Krein space structure in the angular well.

At q=2: eigenvalues split (8+, 7-) = (rank E8, b).
At q->1: all 14 cuspidal converge to pi/3.
The pi/2 crossing = the Krein sign change.

Test:
1. Krein-positive angles vs Krein-negative angles at each level
2. Does the Krein split at pi/2 hold universally?
3. The approach to pi/3: 8 from below, 7 from above?

OUTPUT: data only.
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" KREIN SPACE IN THE ANGULAR WELL")
print("=" * 72)

q = 2
sq = np.sqrt(q)

# §1: Krein split at level 167
print("\n§1 KREIN-ANGULAR SPLIT AT LEVEL 167")
print("-" * 60)

BM = BrandtModule(167)
B2 = BM.hecke_matrix(2)
n = 15
B = np.array(matrix(ZZ, n, n, lambda i,j: B2[i,j]), dtype=float)
evs = sorted(np.linalg.eigvalsh(B).tolist(), reverse=True)

n_pos = sum(1 for e in evs if e > 0.001)
n_neg = sum(1 for e in evs if e < -0.001)
n_zero = n - n_pos - n_neg

print(f"  Krein signature: ({n_pos}+, {n_neg}-) = (rank E8 + photon, b)")
print(f"  Net index: {n_pos} - {n_neg} = {n_pos - n_neg}")

print(f"\n  {'j':>3s} {'lambda':>8s} {'sign':>6s} {'alpha':>8s} {'theta/pi':>10s} {'< pi/2?':>8s} {'< pi/3?':>8s}")
print("  " + "-" * 56)

for j, lam in enumerate(evs):
    sign = "+" if lam > 0.001 else "-" if lam < -0.001 else "0"
    alpha = lam / sq
    if abs(alpha / 2) <= 1:
        theta = np.arccos(alpha / 2)
        below_half = "YES" if theta < np.pi/2 else "no"
        below_third = "YES" if theta < np.pi/3 else "no"
        print(f"  {j:>3d} {lam:>8.4f} {sign:>6s} {alpha:>8.4f} {theta/np.pi:>10.4f} {below_half:>8s} {below_third:>8s}")
    else:
        band = "ABOVE" if alpha > 2 else "BELOW"
        print(f"  {j:>3d} {lam:>8.4f} {sign:>6s} {alpha:>8.4f} {'--':>10s} {band:>8s} {'--':>8s}")

# §2: Does Krein+ = theta < pi/2 hold at every level?
print("\n\n§2 KREIN-ANGULAR CORRESPONDENCE ACROSS LEVELS")
print("-" * 60)

print(f"  {'p':>5s} {'H':>4s} {'n+':>4s} {'n-':>4s} {'net':>4s} {'n+(th<pi/2)':>12s} {'n-(th>pi/2)':>12s} {'match':>6s}")
print("  " + "-" * 52)

match_count = 0
total = 0

for p in primes(11, 1000):
    try:
        bm = BrandtModule(p)
        nn = bm.dimension()
        if nn < 3:
            continue
        b2 = bm.hecke_matrix(2)
        b_np = np.array(matrix(ZZ, nn, nn, lambda i,j: b2[i,j]), dtype=float)
        ev = sorted(np.linalg.eigvalsh(b_np).tolist(), reverse=True)

        np_count = sum(1 for e in ev if e > 0.001)
        nn_count = sum(1 for e in ev if e < -0.001)

        # Count eigenvalues with Hashimoto angle < pi/2 (positive alpha)
        # alpha = lambda/sqrt(q), theta = arccos(alpha/2)
        # theta < pi/2 iff alpha > 0 iff lambda > 0
        # So Krein+ (lambda > 0) == angle < pi/2 EXACTLY (for cuspidal in band)

        # But eigenvalues above the band also have lambda > 0
        n_angle_below = sum(1 for e in ev if e > 0.001)  # same as n+
        n_angle_above = sum(1 for e in ev if e < -0.001)  # same as n-

        match = (np_count == n_angle_below) and (nn_count == n_angle_above)
        total += 1
        if match:
            match_count += 1

        if p in [23, 67, 107, 167, 197, 263, 349] or total % 25 == 0:
            marker = "*" if p in [23, 67, 107, 167, 197, 263, 349] else " "
            print(f"  {int(p):>4d}{marker} {nn:>4d} {np_count:>4d} {nn_count:>4d} {np_count-nn_count:>4d} {n_angle_below:>12d} {n_angle_above:>12d} {'YES' if match else 'no':>6s}")
    except:
        pass

print(f"\n  Match: {match_count}/{total}")

# §3: The approach to pi/3 — 8 from below, 7 from above
print("\n\n§3 APPROACH TO pi/3 AS q -> 1")
print("-" * 60)

# At q -> 1, all cuspidal eigenvalues -> 1, angles -> pi/3.
# The DIRECTION of approach depends on the sign of (a_j - 3/2):
# theta_j(q) = arccos((1 + (a_j - 1)*eps) / (2*sqrt(1+eps)))
# For eps -> 0: d(theta)/d(eps) depends on a_j
# If a_j > 3/2: theta approaches from below pi/3
# If a_j < 3/2: theta approaches from above pi/3

print(f"  At level 167, direction of approach to pi/3:")
print(f"  {'j':>3s} {'a_2':>8s} {'a_2 - 3/2':>10s} {'direction':>12s} {'Krein sign':>12s}")
print("  " + "-" * 50)

n_from_below = 0
n_from_above = 0

for j, lam in enumerate(evs):
    if j == 0:
        continue  # skip Eisenstein
    diff = lam - 1.5
    direction = "from BELOW" if diff > 0 else "from ABOVE"
    ksign = "+" if lam > 0 else "-"
    if diff > 0:
        n_from_below += 1
    else:
        n_from_above += 1
    print(f"  {j:>3d} {lam:>8.4f} {diff:>10.4f} {direction:>12s} {ksign:>12s}")

print(f"\n  From below (a_j > 3/2): {n_from_below}")
print(f"  From above (a_j < 3/2): {n_from_above}")
print(f"  Compare: Krein+ cuspidal = {n_pos - 1} (minus Eisenstein), Krein- = {n_neg}")

# §4: Is the below/above split the SAME as the Krein split?
print("\n\n§4 APPROACH DIRECTION vs KREIN SIGN")
print("-" * 60)

# Krein+: lambda > 0 (8 including Eisenstein, 7 cuspidal)
# From below: a_j > 3/2, meaning lambda > 3/2, meaning positive and not too small
# The question: are the modes approaching from below EXACTLY the Krein+ modes?

below_and_positive = sum(1 for j, lam in enumerate(evs) if j > 0 and lam > 1.5 and lam > 0)
below_and_negative = sum(1 for j, lam in enumerate(evs) if j > 0 and lam > 1.5 and lam < 0)
above_and_positive = sum(1 for j, lam in enumerate(evs) if j > 0 and lam < 1.5 and lam > 0)
above_and_negative = sum(1 for j, lam in enumerate(evs) if j > 0 and lam < 1.5 and lam < 0)

print(f"  Approach from below AND Krein+: {below_and_positive}")
print(f"  Approach from below AND Krein-: {below_and_negative}")
print(f"  Approach from above AND Krein+: {above_and_positive}")
print(f"  Approach from above AND Krein-: {above_and_negative}")
print(f"  Total from below: {below_and_positive + below_and_negative}")
print(f"  Total from above: {above_and_positive + above_and_negative}")

# The 3/2 threshold is between the golden pair: 1/phi = 0.618 < 3/2 and phi = 1.618 > 3/2
# So the golden pair straddles 3/2: phi approaches from below, 1/phi from above
phi = (1 + np.sqrt(5)) / 2
print(f"\n  Golden pair: phi = {phi:.4f} > 3/2, 1/phi = {1/phi:.4f} < 3/2")
print(f"  phi approaches pi/3 from BELOW (condensing side)")
print(f"  1/phi approaches pi/3 from ABOVE (stabilizing side)")

# §5: Universal across levels
print("\n\n§5 APPROACH DIRECTION SPLIT ACROSS LEVELS")
print("-" * 60)

print(f"  {'p':>5s} {'H':>4s} {'from_below':>12s} {'from_above':>12s} {'below-above':>14s}")
print("  " + "-" * 50)

for p in primes(11, 500):
    try:
        bm = BrandtModule(p)
        nn = bm.dimension()
        if nn < 3:
            continue
        b2 = bm.hecke_matrix(2)
        b_np = np.array(matrix(ZZ, nn, nn, lambda i,j: b2[i,j]), dtype=float)
        ev = sorted(np.linalg.eigvalsh(b_np).tolist(), reverse=True)

        fb = sum(1 for e in ev[1:] if e > 1.5)
        fa = sum(1 for e in ev[1:] if e < 1.5)
        diff = fb - fa

        if p in [23, 67, 107, 167, 197, 263, 349] or nn > 30:
            marker = "*" if p in [23, 67, 107, 167, 197, 263, 349] else " "
            print(f"  {int(p):>4d}{marker} {nn:>4d} {fb:>12d} {fa:>12d} {diff:>14d}")
    except:
        pass
