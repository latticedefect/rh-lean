"""
123_sieve_boundary_test.sage
Comprehensive test of the sieve-boundary RH hypothesis.

The golden fold maps r_c -> r_c/phi (inside).
Inside: nonvanishing. Outside: bounded. Boundary: zeros.
The boundary = the Miller planes in the E8 projection.

All primes 11 to 2000. Vectorized theta sweep.
Seven tests. Data only.
"""

from sage.all import *
import numpy as np
import sys

phi = float((1 + sqrt(5)) / 2)
q = 2
sq = np.sqrt(q)
r_c = 1.0 / sq
r_fold = r_c / phi
r_out = phi * r_c

THETA_PTS = 1000
thetas = np.linspace(0, 2*np.pi, THETA_PTS)

def min_det(evs, r):
    u = r * np.exp(-1j * thetas)
    lam_col = np.array(evs)[:, np.newaxis]
    u_row = u[np.newaxis, :]
    P = 1.0 - lam_col * u_row + q * u_row * u_row
    log_det = np.sum(np.log(np.abs(P)), axis=0)
    return np.exp(np.min(log_det))

def get_evs(p):
    BM = BrandtModule(p)
    nn = BM.dimension()
    if nn < 3:
        return None, nn
    B2 = BM.hecke_matrix(2)
    B_np = np.array(matrix(ZZ, nn, nn, lambda i,j: B2[i,j]), dtype=float)
    return np.linalg.eigvalsh(B_np).tolist(), nn

print("=" * 72)
print(" COMPREHENSIVE SIEVE-BOUNDARY TEST — ALL PRIMES TO 2000")
print("=" * 72)

all_primes = [p for p in primes(11, 2000)]
print(f"  {len(all_primes)} primes queued")

# Collect spectra
spectra = []
for p in all_primes:
    evs, nn = get_evs(p)
    if evs is not None:
        spectra.append((int(p), nn, evs))

print(f"  {len(spectra)} primes with H >= 3")
sys.stdout.flush()

# §1: BOUNDARY-ONLY TEST
# min|det| at r_c < min|det| at r_fold AND min|det| at r_out
print(f"\n§1 BOUNDARY-ONLY: min|det| at circle < inside AND outside")
print("-" * 60)

boundary_count = 0
total = 0
boundary_fails = []

for p, nn, evs in spectra:
    d_c = min_det(evs, r_c)
    d_in = min_det(evs, r_fold)
    d_out = min_det(evs, r_out)
    total += 1
    if d_c < d_in and d_c < d_out:
        boundary_count += 1
    else:
        boundary_fails.append((p, nn, d_c, d_in, d_out))

print(f"  Boundary-only: {boundary_count}/{total}")
if boundary_fails:
    print(f"  FAILS:")
    for p, nn, dc, di, do_ in boundary_fails[:10]:
        print(f"    p={p} H={nn} circle={dc:.6f} inside={di:.6f} outside={do_:.6f}")

# §2: INSIDE NONVANISHING
print(f"\n§2 INSIDE NONVANISHING: min|det| > 0 at r_fold = r_c/phi")
print("-" * 60)

inside_pos = 0
inside_data = []
for p, nn, evs in spectra:
    d = min_det(evs, r_fold)
    inside_data.append((p, nn, d))
    if d > 1e-15:
        inside_pos += 1

print(f"  All positive: {inside_pos}/{len(spectra)}")
print(f"  Minimum: {min(d for _,_,d in inside_data):.6f}")

for h_lo, h_hi in [(2,10),(10,20),(20,40),(40,80),(80,170)]:
    bd = [d for _,h,d in inside_data if h_lo <= h < h_hi]
    if bd:
        print(f"    H[{h_lo},{h_hi}): n={len(bd)} mean={np.mean(bd):.4f} min={np.min(bd):.4f}")

# §3: OUTSIDE BOUNDED BELOW
print(f"\n§3 OUTSIDE BOUNDED: min|det| at phi*r_c grows with H")
print("-" * 60)

outside_data = []
for p, nn, evs in spectra:
    d = min_det(evs, r_out)
    outside_data.append((p, nn, d))

print(f"  All positive: {sum(1 for _,_,d in outside_data if d > 0)}/{len(outside_data)}")
print(f"  Minimum: {min(d for _,_,d in outside_data):.4f}")

for h_lo, h_hi in [(2,10),(10,20),(20,40),(40,80),(80,170)]:
    bd = [d for _,h,d in outside_data if h_lo <= h < h_hi]
    if bd:
        print(f"    H[{h_lo},{h_hi}): n={len(bd)} mean={np.mean(bd):.2f} min={np.min(bd):.4f}")

# §4: FOLD-ITERATED RADII (level 167)
print(f"\n§4 FOLD-ITERATED: r_c/phi^n ALL NONVANISHING (p=167)")
print("-" * 60)

evs167 = [e for p,n,e in spectra if p == 167][0]

print(f"  {'n':>4s} {'r/phi^n':>10s} {'min|det|':>12s}")
for n in range(8):
    r = r_c / phi**n
    d = min_det(evs167, r)
    print(f"  {n:>4d} {r:>10.6f} {d:>12.6f}")

# §5: ANGULAR SEPARATION AT q -> 1 (recheck at all primes)
print(f"\n§5 ANGULAR SEPARATION: min|det| angle at q=1.05")
print("-" * 60)

q_test = 1.05
sq_t = np.sqrt(q_test)
thetas_half = np.linspace(0.005, np.pi - 0.005, THETA_PTS)
angle_data = []

for p, nn, evs in spectra:
    evs_interp = [1.0 + (e - 1.0) * (q_test - 1.0) for e in evs]
    lam_col = np.array(evs_interp)[:, np.newaxis]
    u_row = (np.exp(-1j * thetas_half) / sq_t)[np.newaxis, :]
    P = 1.0 - lam_col * u_row + q_test * u_row * u_row
    log_det = np.sum(np.log(np.abs(P)), axis=0)
    idx = np.argmin(log_det)
    angle_data.append((p, nn, thetas_half[idx]))

angles = [a for _,_,a in angle_data]
near_pi3 = sum(1 for a in angles if abs(a - np.pi/3) < 0.1)

print(f"  Primes: {len(angle_data)}")
print(f"  Mean angle/pi: {np.mean(angles)/np.pi:.6f}")
print(f"  Std/pi: {np.std(angles)/np.pi:.6f}")
print(f"  Near pi/3: {near_pi3}/{len(angle_data)} = {100.0*near_pi3/len(angle_data):.1f}%")

# §6: MASS GAP DEFICIT
print(f"\n§6 MASS GAP = DEFICIT FROM GOLDEN FOLD")
print("-" * 60)

print(f"  {'q':>4s} {'phi^2-q':>10s} {'(sqrt(q)-1)^2':>14s}")
for qv in [2, 3, 5, 7, 11, 13]:
    print(f"  {qv:>4d} {phi**2-qv:>10.4f} {(np.sqrt(qv)-1)**2:>14.6f}")

# §7: PRODUCT OF INSIDE BOUNDS ACROSS LEVELS
print(f"\n§7 PRODUCT TEST: does the inside bound GROW across the tower?")
print("-" * 60)

# Running product of min|det| at r_fold across primes
running = 1.0
checkpoints = [10, 25, 50, 100, 150, 200, 300]
checkpoint_idx = 0

print(f"  {'primes':>8s} {'last p':>8s} {'running product':>16s} {'log':>10s}")

for i, (p, nn, evs) in enumerate(spectra):
    d = min_det(evs, r_fold)
    running *= d
    if (i+1) in checkpoints or i == len(spectra)-1:
        print(f"  {i+1:>8d} {p:>8d} {running:>16.4e} {np.log(running):>10.2f}")

print(f"\n  Running product > 0 throughout: {running > 0}")

# §8: KREIN SIGNATURE ACROSS ALL PRIMES
print(f"\n§8 KREIN SIGNATURE: n+ vs n- across all primes")
print("-" * 60)

krein_data = []
for p, nn, evs in spectra:
    np_ = sum(1 for e in evs if e > 0.001)
    nm = sum(1 for e in evs if e < -0.001)
    krein_data.append((p, nn, np_, nm, np_ - nm))

net_positive = sum(1 for _,_,_,_,net in krein_data if net > 0)
net_zero = sum(1 for _,_,_,_,net in krein_data if net == 0)
net_negative = sum(1 for _,_,_,_,net in krein_data if net < 0)

print(f"  Net Krein index > 0: {net_positive}/{len(krein_data)}")
print(f"  Net Krein index = 0: {net_zero}/{len(krein_data)}")
print(f"  Net Krein index < 0: {net_negative}/{len(krein_data)}")

# §9: SUMMARY
print(f"\n{'=' * 72}")
print(f" SUMMARY")
print(f"{'=' * 72}")
print(f"  Primes tested: {len(spectra)} (p = 11 to {spectra[-1][0]})")
print(f"  H range: {spectra[0][1]} to {spectra[-1][1]}")
print(f"  §1 Boundary-only: {boundary_count}/{total}")
print(f"  §2 Inside positive: {inside_pos}/{len(spectra)}")
print(f"  §3 Outside positive: {sum(1 for _,_,d in outside_data if d>0)}/{len(outside_data)}")
print(f"  §5 Angular near pi/3: {near_pi3}/{len(angle_data)}")
print(f"  §7 Running product > 0: {running > 0}")
print(f"  §8 Krein net > 0: {net_positive}, = 0: {net_zero}, < 0: {net_negative}")
