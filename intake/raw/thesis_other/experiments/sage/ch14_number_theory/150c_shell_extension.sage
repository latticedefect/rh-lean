#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
150c_shell_extension.sage — THE SHELL DECOMPOSITION TO H=100

119f's Z/2-rigidity at |S|=2: for U < log(p2)/2, the bracket Db(q) is
the SAME integer for every pair => period or anti-period exactly.
The pigeonhole: 2U/log(p2) < 1 => at most one integer in the bracket.

At |S|=3: the shell boundaries are the BEST SIMULTANEOUS APPROXIMATION
vectors — the ones with smallest |lag|. These are the 3D analog of the
CF convergents. Each shell contains all commas between two consecutive
best-approximation heights.

THE TEST: does the per-shell signed sum stay bounded as H grows to 100?
If yes, |D(H)| <= max_shell_D * #shells, and #shells grows as log^2(H)
(the 2D Ostrowski block count).
"""
import math, json

LOG2 = math.log(2)
LOG3 = math.log(3)
LOG5 = math.log(5)
U = 0.5
H_MAX = 100

print("=" * 72)
print("150c: shell decomposition to H = 100")
print("=" * 72)

# Enumerate all commas
def commas_s3(H):
    out = []
    for a in range(-int(H/LOG2)-1, int(H/LOG2)+2):
        ha = abs(a)*LOG2
        if ha > H: continue
        for b in range(-int((H-ha)/LOG3)-1, int((H-ha)/LOG3)+2):
            hab = ha + abs(b)*LOG3
            if hab > H: continue
            for c in range(-int((H-hab)/LOG5)-1, int((H-hab)/LOG5)+2):
                ht = hab + abs(c)*LOG5
                if ht > H or ht == 0: continue
                Lv = a*LOG2 + b*LOG3 + c*LOG5
                if 0 < abs(Lv) <= U:
                    sign = 1 if ((a+b+c) % 2 == 0) else -1
                    out.append((ht, sign, a, b, c, Lv))
    return out

print("  Enumerating commas to H = %d..." % H_MAX)
cs = commas_s3(H_MAX)
cs.sort()
N = len(cs)
print("  N = %d commas" % N)

# Find best approximation vectors — commas with smallest |lag|
# These define the natural shell boundaries
bav = sorted(cs, key=lambda x: abs(x[5]))  # sort by |lag|
# Take UNIQUE best-approximation heights (pairs have same height)
seen_heights = set()
shell_boundaries = [0.0]  # start at 0
for lag_abs, ht, sign, a, b, c, Lv in [(abs(x[5]), x[0], x[1], x[2], x[3], x[4], x[5]) for x in bav]:
    ht_round = round(ht, 6)
    if ht_round not in seen_heights and ht_round > 1.0:
        seen_heights.add(ht_round)
        shell_boundaries.append(ht)
    if len(shell_boundaries) > 60:
        break
shell_boundaries.sort()
shell_boundaries.append(H_MAX + 1)  # final boundary

print("  %d shell boundaries (best-approximation heights)" % len(shell_boundaries))
print("  First 15: %s" % ['%.2f' % h for h in shell_boundaries[:15]])

# Accumulate D per shell
print("\n--- Shell-by-shell signed sums ---")
print("  %3s | %8s %8s | %5s | %7s | %8s | %8s" %
      ('#', 'h_lo', 'h_hi', 'n', 'D_shell', 'D_total', 'max|D|'))
print("  %3s-+-%8s-%8s-+-%5s-+-%7s-+-%8s-+-%8s" %
      ('-'*3, '-'*8, '-'*8, '-'*5, '-'*7, '-'*8, '-'*8))

D_global = 0
maxD_global = 0
ci = 0  # comma index
max_shell_D = 0
shell_data = []

for si in range(len(shell_boundaries) - 1):
    h_lo = shell_boundaries[si]
    h_hi = shell_boundaries[si + 1]
    D_shell = 0
    n_shell = 0

    while ci < N and cs[ci][0] <= h_hi:
        ht, sign, a, b, c, Lv = cs[ci]
        if ht > h_lo:
            D_shell += sign
            n_shell += 1
            D_global += sign
            if abs(D_global) > maxD_global:
                maxD_global = abs(D_global)
        ci += 1

    if n_shell > 0:
        if abs(D_shell) > max_shell_D:
            max_shell_D = abs(D_shell)
        shell_data.append({
            'si': si, 'h_lo': h_lo, 'h_hi': h_hi,
            'n': n_shell, 'D_shell': D_shell,
            'D_global': D_global, 'maxD': maxD_global,
        })
        if n_shell >= 5 or abs(D_shell) >= 4:
            print("  %3d | %8.3f %8.3f | %5d | %+7d | %+8d | %8d" %
                  (si, h_lo, h_hi, n_shell, D_shell, D_global, maxD_global))

print("\n  Total shells with commas: %d" % len(shell_data))
print("  max per-shell |D_shell|: %d" % max_shell_D)
print("  global max|D|: %d" % maxD_global)

# The per-shell |D_shell| trajectory
shell_Ds = [abs(s['D_shell']) for s in shell_data]
print("\n  Per-shell |D_shell| values: %s" % shell_Ds)

# Histogram of per-shell |D_shell|
from collections import Counter
hist = Counter(shell_Ds)
print("  Histogram: %s" % dict(sorted(hist.items())))

# =====================================================================
# THE KEY COMPARISON: per-shell vs per-bin
# =====================================================================
print("\n--- Comparison: shells vs fixed-width bins ---")

# Fixed-width bins (from 150b)
bw = 2.0
nb = int(H_MAX / bw) + 1
bd = [0] * nb
for ht, sign, a, b, c, Lv in cs:
    bi = min(int(ht / bw), nb - 1)
    bd[bi] += sign
max_bin_D = max(abs(d) for d in bd)

print("  max|D_shell| (best-approx shells): %d" % max_shell_D)
print("  max|D_bin|   (fixed-width w=2):     %d" % max_bin_D)
print("  #shells: %d" % len(shell_data))
print("  #bins:   %d" % sum(1 for d in bd if d != 0))

# =====================================================================
# THE SCALING TEST: does max|D_shell| grow as H grows?
# =====================================================================
print("\n--- Shell max|D| trajectory across H ---")
print("  %5s | %5s | %9s | %6s | %12s" %
      ('H', 'shells', 'maxDshell', 'max|D|', 'max|D|/log2H'))
print("  %5s-+-%5s-+-%9s-+-%6s-+-%12s" %
      ('-'*5, '-'*5, '-'*9, '-'*6, '-'*12))

for H_cut in [15, 20, 25, 30, 35, 40, 50, 60, 70, 80, 90, 100]:
    # Find shells up to H_cut
    shells_cut = [s for s in shell_data if s['h_lo'] < H_cut]
    if not shells_cut:
        continue
    max_sd = max(abs(s['D_shell']) for s in shells_cut)
    # Recompute max|D| up to H_cut
    D_run = 0
    maxD_run = 0
    for ht, sign, a, b, c, Lv in cs:
        if ht > H_cut:
            break
        D_run += sign
        if abs(D_run) > maxD_run:
            maxD_run = abs(D_run)
    lg2H = math.log(H_cut)**2
    CS = float(maxD_run) / lg2H
    print("  %5d | %5d | %9d | %6d | %12.4f" %
          (H_cut, len(shells_cut), max_sd, maxD_run, CS))

print("""
  Read the trajectory. Does max|D_shell| stay bounded?
  If yes: the best-approximation shells give BOUNDED per-block sums,
  and |D(H)| <= max|D_shell| * max_running_excursion_per_shell.
""")

# Save
results = {
    'H_max': int(H_MAX), 'N': int(N),
    'n_shells': len(shell_data),
    'max_shell_D': int(max_shell_D),
    'max_bin_D': int(max_bin_D),
    'global_maxD': int(maxD_global),
    'shell_Ds': [int(d) for d in shell_Ds],
}
with open('_out/150c_shell_extension.json', 'w') as f:
    json.dump(results, f, indent=2)
print("\n[JSON -> _out/150c_shell_extension.json]")
