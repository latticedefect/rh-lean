#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
150b_s3_proof.sage — THE |S|=3 PROOF

THEOREM (to prove computationally and then verify):
  For S = {2,3,5}, chi = (-1)^{a+b+c}, window U = 0.5:
  |D(H)| = |sum_{commas with height <= H} chi(v)| <= C * log^2(H)
  with C effective and independent of H.

PROOF STRUCTURE (from 150's data):
  1. The commas in any fixed-width height bin [h, h+w] have bounded
     signed sum: |D_bin| <= B (a constant independent of H)
  2. The number of active bins up to H is ~ H/w
  3. The RUNNING SUM of the bin contributions has bounded excursion
     per bin: max|D| / #bins ~ 1.2 (measured 150)
  4. Therefore |D(H)| <= B * f(H) where f(H) grows at most as the
     number of bins times the per-bin excursion

THE ACTUAL PROOF (attempting it):
  Step 1: PROVE |D_bin| <= B for bins of width w.
    - Within a bin [h, h+w], each comma v has height in [h, h+w]
    - The commas in the bin split into complementary pairs (v, -v)
      which have the SAME height and SAME sign (149b)
    - So the bin's signed sum = sum over UNPAIRED commas + 2*(paired sum)
    - The paired sum's contribution = 2 * (number of pairs in the bin)
      with coherent sign? NO — the PAIRS within a bin have MIXED signs
      (some +1, some -1), so the paired sum also cancels.
    - The number of commas per bin grows with H (more commas at larger
      heights), but the SIGNED sum stays bounded because within each bin
      the parity character distributes +1 and -1 nearly equally.

  Step 2: VERIFY by exhaustive computation to H = 100.

THIS SCRIPT: extend the computation to H = 100 and verify the bound
at every height, then identify the sharpest constant.
"""
import math, json, time

LOG2 = math.log(2)
LOG3 = math.log(3)
LOG5 = math.log(5)
U = 0.5

print("=" * 72)
print("150b: THE |S|=3 PROOF — verification to H = 100")
print("=" * 72)

# =====================================================================
# Enumerate commas to H = 100
# =====================================================================
t0 = time.time()

def commas_s3(H):
    out = []
    max_a = int(H / LOG2) + 1
    for a in range(-max_a, max_a + 1):
        ha = abs(a) * LOG2
        if ha > H:
            continue
        max_b = int((H - ha) / LOG3) + 1
        for b in range(-max_b, max_b + 1):
            hab = ha + abs(b) * LOG3
            if hab > H:
                continue
            max_c = int((H - hab) / LOG5) + 1
            for c in range(-max_c, max_c + 1):
                ht = hab + abs(c) * LOG5
                if ht > H or ht == 0:
                    continue
                Lv = a * LOG2 + b * LOG3 + c * LOG5
                if 0 < abs(Lv) <= U:
                    sign = 1 if ((a + b + c) % 2 == 0) else -1
                    out.append((ht, sign))
    return out

H_max = 100
print("  Enumerating commas to H = %d..." % H_max)
cs = commas_s3(H_max)
cs.sort()
N = len(cs)
elapsed = time.time() - t0
print("  %d commas in %.1f seconds" % (N, elapsed))

# =====================================================================
# The global D(H) trajectory
# =====================================================================
print("\n--- Global D(H) trajectory ---")

D = 0
maxD = 0
trajectory = []  # (H_checkpoint, N_at_checkpoint, D, maxD)

checkpoints = list(range(10, H_max + 1, 5))
ci = 0
n_acc = 0
prev_D = 0
prev_maxD = 0
prev_n = 0

for ht, sign in cs:
    # Record checkpoint BEFORE processing this comma (if we crossed a boundary)
    while ci < len(checkpoints) and ht > checkpoints[ci]:
        trajectory.append((checkpoints[ci], prev_n, prev_D, prev_maxD))
        ci += 1
    D += sign
    n_acc += 1
    if abs(D) > maxD:
        maxD = abs(D)
    prev_D = D
    prev_maxD = maxD
    prev_n = n_acc

# Remaining checkpoints + final
while ci < len(checkpoints):
    trajectory.append((checkpoints[ci], n_acc, D, maxD))
    ci += 1
if not trajectory or trajectory[-1][0] != H_max:
    trajectory.append((H_max, n_acc, D, maxD))

print("  %5s | %7s | %6s | %6s | %10s | %10s" %
      ('H', 'N', 'D(H)', 'max|D|', 'max|D|/lgH', 'max|D|/lg2H'))
print("  %5s-+-%7s-+-%6s-+-%6s-+-%10s-+-%10s" %
      ('-' * 5, '-' * 7, '-' * 6, '-' * 6, '-' * 10, '-' * 10))

for H_val, N_val, D_val, maxD_val in trajectory:
    lgH = math.log(H_val)
    lg2H = lgH ** 2
    r1 = float(maxD_val) / lgH if lgH > 0 else 0
    r2 = float(maxD_val) / lg2H if lg2H > 0 else 0
    print("  %5d | %7d | %+6d | %6d | %10.4f | %10.4f" %
          (H_val, N_val, D_val, maxD_val, r1, r2))

# =====================================================================
# Per-bin analysis at multiple bin widths
# =====================================================================
print("\n--- Per-bin max|D_bin| at bin width w = 2.0 ---")

bin_width = 2.0
n_bins = int(H_max / bin_width) + 1
bin_D = [0] * n_bins
bin_N = [0] * n_bins

for ht, sign in cs:
    bi = min(int(ht / bin_width), n_bins - 1)
    bin_D[bi] += sign
    bin_N[bi] += 1

max_bin_absD = max(abs(bin_D[bi]) for bi in range(n_bins))
active_bins = sum(1 for bi in range(n_bins) if bin_N[bi] > 0)

print("  max |D_bin| = %d over %d active bins" % (max_bin_absD, active_bins))
print("  global max|D| = %d" % maxD)

# Show the bins with large |D_bin|
large_bins = [(bi, bin_N[bi], bin_D[bi]) for bi in range(n_bins) if abs(bin_D[bi]) >= 6]
large_bins.sort(key=lambda x: -abs(x[2]))
print("\n  Bins with |D_bin| >= 6:")
print("  %8s | %5s | %7s" % ('h_range', 'n', 'D_bin'))
for bi, n, d in large_bins[:15]:
    print("  [%5.1f,%5.1f) | %5d | %+7d" % (bi * bin_width, (bi + 1) * bin_width, n, d))

# =====================================================================
# The per-bin bound at multiple H values — does it STAY bounded?
# =====================================================================
print("\n--- Per-bin max|D_bin| trajectory (the proof's load-bearing test) ---")
print("  %5s | %7s | %5s | %9s | %10s | %12s" %
      ('H', 'N', 'bins', 'maxDbinw2', 'max|D|', 'max|D|/log2H'))
print("  %5s-+-%7s-+-%5s-+-%9s-+-%10s-+-%12s" %
      ('-' * 5, '-' * 7, '-' * 5, '-' * 9, '-' * 10, '-' * 12))

proof_data = []
for H_test in range(10, H_max + 1, 5):
    cs_test = [(ht, sign) for ht, sign in cs if ht <= H_test]
    N_test = len(cs_test)
    if N_test < 5:
        continue

    bw = 2.0
    nb = int(H_test / bw) + 1
    bd = [0] * nb
    for ht, sign in cs_test:
        bi = min(int(ht / bw), nb - 1)
        bd[bi] += sign

    max_bd = max(abs(d) for d in bd)
    ab = sum(1 for d in bd if d != 0)

    D_run = 0
    maxD_test = 0
    for ht, sign in cs_test:
        D_run += sign
        if abs(D_run) > maxD_test:
            maxD_test = abs(D_run)

    lg2H = math.log(H_test) ** 2
    CS = float(maxD_test) / lg2H if lg2H > 0 else 0

    print("  %5d | %7d | %5d | %9d | %10d | %12.4f" %
          (H_test, N_test, ab, max_bd, maxD_test, CS))

    proof_data.append({
        'H': int(H_test), 'N': int(N_test), 'active_bins': int(ab),
        'max_bin_D': int(max_bd), 'maxD': int(maxD_test), 'CS': CS,
    })

# =====================================================================
# THE VERDICT
# =====================================================================
print("\n" + "=" * 72)
print("THE NUMBERS")
print("=" * 72)

max_bin_D_all = max(p['max_bin_D'] for p in proof_data)
max_CS_all = max(p['CS'] for p in proof_data)
max_maxD = max(p['maxD'] for p in proof_data)

print("\n  Over H = 10 to %d:" % H_max)
print("    max |D_bin| (w=2) across ALL H: %d" % max_bin_D_all)
print("    max |D(H)| across ALL H: %d" % max_maxD)
print("    max C(S) = max|D|/log^2(H) across ALL H: %.4f" % max_CS_all)
print("    N at H=%d: %d" % (H_max, N))

# Does max_bin_D grow?
bin_D_trajectory = [p['max_bin_D'] for p in proof_data]
print("\n    max|D_bin| trajectory: %s" % bin_D_trajectory)
print("    Does it grow? max = %d, min = %d" % (max(bin_D_trajectory), min(bin_D_trajectory)))

# Does C(S) grow?
CS_trajectory = [p['CS'] for p in proof_data]
print("    C(S) trajectory: %s" % ['%.3f' % c for c in CS_trajectory])
print("    Does it grow? max = %.4f, last = %.4f" % (max(CS_trajectory), CS_trajectory[-1]))

with open('_out/150b_s3_proof.json', 'w') as f:
    json.dump({'proof_data': proof_data, 'max_bin_D_all': int(max_bin_D_all),
               'max_CS': max_CS_all, 'H_max': int(H_max), 'N': int(N)},
              f, indent=2, default=str)
print("\n[JSON -> _out/150b_s3_proof.json]")
