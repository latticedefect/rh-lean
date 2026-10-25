#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
150d_interpair_cancellation.sage — CHASE THE INTER-PAIR CANCELLATION

The mechanism (150c anatomy): within each best-approximation shell,
the four complementary pairs have imbalances that grow (~sqrt(N_shell))
but their SIGNED SUM (= D_shell) stays bounded because the imbalances
carry balanced signs.

THE QUESTION: is the sign balance ALGEBRAIC (forced by the lattice) or
STATISTICAL (a coincidence)?

THE TEST:
  (a) For each shell, compute ALL FOUR pair imbalances with signs
  (b) Track: is there a FIXED SIGN PATTERN across shells? (algebraic)
      Or do the signs vary randomly? (statistical)
  (c) The KEY: do the pair imbalances correlate ACROSS shells?
      If pair A is positive in one shell, is it positive in the next?
  (d) The pigeonhole test: does 119f's pigeonhole argument extend to
      |S|=3? At |S|=2, the rigidity comes from 2U/log(p2) < 1 forcing
      the bracket to be a single integer. At |S|=3, the analog:
      does the SHELL STRUCTURE force each pair's sign within a shell?

If the signs are algebraically forced: the proof is immediate
(bounded D_shell = forced cancellation of bounded-sign imbalances).
If statistical: the proof needs a probabilistic argument.
"""
import math, json

LOG2, LOG3, LOG5 = math.log(2), math.log(3), math.log(5)
U = 0.5
H_MAX = 100

print("=" * 72)
print("150d: CHASE THE INTER-PAIR CANCELLATION")
print("=" * 72)

# Enumerate all commas with coset info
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
                    coset = (a%2, b%2, c%2)
                    out.append((ht, sign, coset))
    return out

cs = commas_s3(H_MAX)
cs.sort()
N = len(cs)

# Best-approximation shell boundaries (from 150c)
bav = sorted(cs, key=lambda x: abs(x[0]))  # need the lag... wait
# Recompute with lag
def commas_s3_full(H):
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
                    coset = (a%2, b%2, c%2)
                    out.append((ht, sign, coset, Lv))
    return out

cs_full = commas_s3_full(H_MAX)
cs_full.sort()

# Shell boundaries from best approximations (smallest |lag|)
bav = sorted(cs_full, key=lambda x: abs(x[3]))
seen_ht = set()
shell_bounds = [0.0]
for _, _, _, Lv in bav:
    ht_candidates = [x[0] for x in cs_full if abs(abs(x[3]) - abs(Lv)) < 1e-10]
    for h in ht_candidates:
        hr = round(h, 4)
        if hr not in seen_ht and hr > 1.0:
            seen_ht.add(hr)
            shell_bounds.append(h)
    if len(shell_bounds) > 80:
        break
shell_bounds = sorted(set(round(h, 6) for h in shell_bounds))
shell_bounds.append(H_MAX + 1)

def complement(c):
    return tuple((1 - x) % 2 for x in c)

# The four complementary pairs at |S|=3:
# pair0: (0,0,0) <-> (1,1,1)  [both even/odd sum = 0/3]
# pair1: (0,0,1) <-> (1,1,0)  [sum 1/2]
# pair2: (0,1,0) <-> (1,0,1)  [sum 1/2]
# pair3: (0,1,1) <-> (1,0,0)  [sum 2/1]
pairs = [
    ((0,0,0), (1,1,1)),
    ((0,0,1), (1,1,0)),
    ((0,1,0), (1,0,1)),
    ((0,1,1), (1,0,0)),
]
# Sign of each coset: +1 if even sum, -1 if odd
def coset_sign(c):
    return 1 if sum(c) % 2 == 0 else -1

# For each pair, the "signed imbalance" = sign_c * N_c + sign_c_bar * N_c_bar
# = sign_c * (N_c - N_c_bar)  [since sign_c = -sign_c_bar]
# So the signed pair contribution = sign_c * (N_c - N_c_bar)

print("\n--- Per-shell, per-pair signed imbalances ---")
print("  %3s | %5s | %7s | %8s %8s %8s %8s | %7s" %
      ('sh', 'n', 'D_sh', 'pair0', 'pair1', 'pair2', 'pair3', 'sum'))
print("  %3s-+-%5s-+-%7s-+-%8s-%8s-%8s-%8s-+-%7s" %
      ('-'*3, '-'*5, '-'*7, '-'*8, '-'*8, '-'*8, '-'*8, '-'*7))

all_pair_contribs = []  # list of (shell_idx, [p0, p1, p2, p3])
ci = 0
for si in range(len(shell_bounds) - 1):
    h_lo = shell_bounds[si]
    h_hi = shell_bounds[si + 1]

    # Collect commas in this shell
    shell_commas = []
    while ci < len(cs_full) and cs_full[ci][0] <= h_hi:
        if cs_full[ci][0] > h_lo:
            shell_commas.append(cs_full[ci])
        ci += 1

    if len(shell_commas) < 4:
        continue

    # Count per coset
    cpop = {}
    for _, _, co, _ in shell_commas:
        cpop[co] = cpop.get(co, 0) + 1

    # Compute signed pair contributions
    pair_contribs = []
    for c_even, c_odd in pairs:
        n_even = cpop.get(c_even, 0)
        n_odd = cpop.get(c_odd, 0)
        # signed contribution = n_even - n_odd (even gets +1, odd gets -1)
        pair_contribs.append(n_even - n_odd)

    D_shell = sum(pair_contribs)
    n_shell = len(shell_commas)

    all_pair_contribs.append((si, n_shell, D_shell, pair_contribs))

    if n_shell >= 20 or abs(D_shell) >= 4:
        print("  %3d | %5d | %+7d | %+8d %+8d %+8d %+8d | %+7d" %
              (si, n_shell, D_shell,
               pair_contribs[0], pair_contribs[1], pair_contribs[2], pair_contribs[3],
               sum(pair_contribs)))

# =====================================================================
# THE SIGN PATTERN TEST
# =====================================================================
print("\n--- Sign pattern test ---")
print("  For each pair, track the SIGN of its contribution across shells")
print("  (+ or - or 0). If the pattern is fixed, it's algebraic.\n")

for pi in range(4):
    signs = ['+' if pc[3][pi] > 0 else ('-' if pc[3][pi] < 0 else '0') for pc in all_pair_contribs]
    n_pos = signs.count('+')
    n_neg = signs.count('-')
    n_zero = signs.count('0')
    print("  pair%d %s <-> %s: %d+, %d-, %d zero" %
          (pi, pairs[pi][0], pairs[pi][1], n_pos, n_neg, n_zero))
    # Is the sign FIXED?
    if n_pos > 0 and n_neg == 0:
        print("    FIXED POSITIVE (algebraic?)")
    elif n_neg > 0 and n_pos == 0:
        print("    FIXED NEGATIVE (algebraic?)")
    else:
        print("    MIXED (not fixed)")

# =====================================================================
# THE CROSS-PAIR CORRELATION
# =====================================================================
print("\n--- Cross-pair correlation matrix ---")
print("  Does pair A's sign predict pair B's sign across shells?")

n_shells = len(all_pair_contribs)
for pi in range(4):
    row = []
    for pj in range(4):
        # Compute correlation of signs
        agree = sum(1 for pc in all_pair_contribs
                    if pc[3][pi] * pc[3][pj] > 0)
        disagree = sum(1 for pc in all_pair_contribs
                       if pc[3][pi] * pc[3][pj] < 0)
        total = agree + disagree
        corr = (agree - disagree) / float(total) if total > 0 else 0
        row.append(corr)
    print("  pair%d: %s" % (pi, ['%+.3f' % c for c in row]))

# =====================================================================
# THE CANCELLATION RATIO per shell
# =====================================================================
print("\n--- Cancellation ratio: |D_shell| / sum|pair_contribs| ---")
print("  If ratio << 1: strong inter-pair cancellation")
print("  If ratio ~ 1: no cancellation (one pair dominates)")

ratios = []
for si, n, D, pcs in all_pair_contribs:
    total_abs = sum(abs(p) for p in pcs)
    if total_abs > 0:
        ratio = abs(D) / float(total_abs)
        ratios.append(ratio)

print("  mean cancellation ratio: %.4f" % (sum(ratios)/len(ratios)))
print("  min:  %.4f" % min(ratios))
print("  max:  %.4f" % max(ratios))
print("  median: %.4f" % sorted(ratios)[len(ratios)//2])

# How many shells have ratio < 0.5 (strong cancellation)?
strong = sum(1 for r in ratios if r < 0.5)
print("  shells with ratio < 0.5 (strong cancellation): %d/%d = %.1f%%" %
      (strong, len(ratios), 100.0*strong/len(ratios)))

# =====================================================================
# THE TOTAL SIGNED SUM OF PAIRS: does it telescope?
# =====================================================================
print("\n--- Running D by pair accumulation ---")
print("  Accumulate D_shell = sum of 4 pair contributions per shell")
print("  Track: does the running sum stay bounded?")

D_run = 0
maxD_run = 0
for si, n, D, pcs in all_pair_contribs:
    D_run += D
    if abs(D_run) > maxD_run:
        maxD_run = abs(D_run)

print("  final D = %+d, max|D| = %d, #shells = %d" %
      (D_run, maxD_run, len(all_pair_contribs)))
print("  max|D| / #shells = %.2f" % (float(maxD_run)/len(all_pair_contribs)))

# Save
results = {
    'n_shells': len(all_pair_contribs),
    'max_D_shell': max(abs(pc[2]) for pc in all_pair_contribs),
    'cancellation_ratio_mean': sum(ratios)/len(ratios),
    'cancellation_ratio_median': sorted(ratios)[len(ratios)//2],
    'maxD': int(maxD_run),
}
with open('_out/150d_interpair_cancellation.json', 'w') as f:
    json.dump(results, f, indent=2, default=str)
print("\n[JSON -> _out/150d_interpair_cancellation.json]")
