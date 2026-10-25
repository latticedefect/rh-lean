#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
138_ostrowski_s3.sage — THE |S|=3 BLOCK DECOMPOSITION

At |S|=2 (119), D(H) decomposes into Ostrowski blocks along the CF
convergents of log2/log3. Each block contributes O(1) to the signed
sum because the parity character alternates within it.

At |S|=3 the commas live on a 2D lattice. The question: does D(H)
STILL decompose into blocks with bounded contribution, and what is
the block structure?

THE APPROACH (data-first, no baked conclusions):
1. Enumerate all commas at S = {2,3,5} to H = 40
2. Order by height and accumulate D(H) (the signed sum)
3. Locate the JUMPS — where |D| changes by more than 1
4. Identify what lattice vectors cause the jumps
5. Test whether the jump-causing vectors are CF-convergent-related
6. Measure the per-block signed contribution
"""
import math, json

LOG2 = math.log(2)
LOG3 = math.log(3)
LOG5 = math.log(5)
U = 0.5

print("=" * 72)
print("138: |S|=3 block decomposition — where the jumps are")
print("=" * 72)

# =====================================================================
# A. Enumerate commas at S = {2,3,5}, ordered by height
# =====================================================================

def commas_s3(H):
    out = []
    for a in range(-int(H/LOG2)-1, int(H/LOG2)+2):
        ha = abs(a)*LOG2
        if ha > H:
            continue
        for b in range(-int((H-ha)/LOG3)-1, int((H-ha)/LOG3)+2):
            hab = ha + abs(b)*LOG3
            if hab > H:
                continue
            for c in range(-int((H-hab)/LOG5)-1, int((H-hab)/LOG5)+2):
                ht = hab + abs(c)*LOG5
                if ht > H or ht == 0:
                    continue
                Lv = a*LOG2 + b*LOG3 + c*LOG5
                if 0 < abs(Lv) <= U:
                    sign = 1 if ((a+b+c) % 2 == 0) else -1
                    out.append((ht, sign, a, b, c, Lv))
    return out

H_max = 40
cs = commas_s3(H_max)
cs.sort()
N = len(cs)
print(f"\n  {N} commas at S={{2,3,5}}, H<={H_max}")

# =====================================================================
# B. Accumulate D(H) and find the jumps
# =====================================================================

D = 0
maxD = 0
trajectory = []  # (height, D, sign, a, b, c, Lv)
jumps = []       # entries where |delta D| causes max|D| to increase

prev_maxD = 0
for i, (ht, sign, a, b, c, Lv) in enumerate(cs):
    D += sign
    if abs(D) > maxD:
        maxD = abs(D)
    trajectory.append((ht, D, sign, a, b, c, Lv))
    if abs(D) > prev_maxD:
        jumps.append((i, ht, D, sign, a, b, c, Lv))
        prev_maxD = abs(D)

print(f"  final D = {D}, max|D| = {maxD}")
print(f"  {len(jumps)} max|D|-increasing events")

# =====================================================================
# C. The jump table — what vectors cause max|D| to grow?
# =====================================================================
print(f"\n--- C. Jump table (events where max|D| increases) ---")
print(f"  {'idx':>5s} | {'height':>8s} | {'D':>4s} | {'sign':>4s} | {'(a,b,c)':>12s} | {'lag':>10s} | {'2^a*3^b*5^c':>15s}")
print(f"  {'-'*5}-+-{'-'*8}-+-{'-'*4}-+-{'-'*4}-+-{'-'*12}-+-{'-'*10}-+-{'-'*15}")
for idx, ht, d, sign, a, b, c, Lv in jumps:
    frac = "2^%d*3^%d*5^%d" % (a, b, c)
    print(f"  {idx:5d} | {ht:8.4f} | {d:4d} | {sign:+4d} | ({a:3d},{b:3d},{c:3d}) | {Lv:10.6f} | {frac}")

# =====================================================================
# D. The per-pair CF convergents — are the jumps at convergent vectors?
# =====================================================================
print(f"\n--- D. CF convergents of the three pairs ---")

from sage.all import continued_fraction, RealField
RR200 = RealField(200)

pairs = [
    ('log2/log3', RR200(log(RR200(2)))/RR200(log(RR200(3)))),
    ('log2/log5', RR200(log(RR200(2)))/RR200(log(RR200(5)))),
    ('log3/log5', RR200(log(RR200(3)))/RR200(log(RR200(5)))),
]

convergents_data = {}
for name, theta in pairs:
    cf = continued_fraction(theta)
    convs = []
    for n in range(20):
        p = int(cf.numerator(n))
        q = int(cf.denominator(n))
        convs.append((p, q))
    convergents_data[name] = convs
    print(f"  {name} = {float(theta):.8f}")
    print(f"    convergents p/q: {convs[:10]}")

# For each jump vector (a,b,c), check if any pair (a_i, a_j) is near a convergent
print(f"\n--- E. Jump vectors vs convergents ---")
print(f"  For each jump, check if any pair of exponents is a CF convergent")
print()

for idx, ht, d, sign, a, b, c, Lv in jumps:
    matches = []
    # Check (a,b) vs log2/log3 convergents
    for p, q in convergents_data['log2/log3']:
        if q > 0 and (abs(a) == q and abs(b) == p) or (abs(a) == p and abs(b) == q):
            matches.append(f"({a},{b}) ~ log2/log3 conv {p}/{q}")
    # Check (a,c) vs log2/log5 convergents
    for p, q in convergents_data['log2/log5']:
        if q > 0 and (abs(a) == q and abs(c) == p) or (abs(a) == p and abs(c) == q):
            matches.append(f"({a},{c}) ~ log2/log5 conv {p}/{q}")
    # Check (b,c) vs log3/log5 convergents
    for p, q in convergents_data['log3/log5']:
        if q > 0 and (abs(b) == q and abs(c) == p) or (abs(b) == p and abs(c) == q):
            matches.append(f"({b},{c}) ~ log3/log5 conv {p}/{q}")

    match_str = '; '.join(matches) if matches else '(no convergent match)'
    print(f"  ({a:3d},{b:3d},{c:3d}) D={d:+3d}: {match_str}")

# =====================================================================
# F. The D(H) trajectory — where does it drift?
# =====================================================================
print(f"\n--- F. D(H) trajectory (sampled at regular height intervals) ---")
print(f"  {'H':>6s} | {'N(H)':>6s} | {'D(H)':>5s} | {'max|D|':>6s} | {'D/sqN':>7s}")
print(f"  {'-'*6}-+-{'-'*6}-+-{'-'*5}-+-{'-'*6}-+-{'-'*7}")

h_checkpoints = list(range(5, H_max+1, 5))
D_acc = 0
maxD_acc = 0
ci = 0
n_acc = 0
for ht, sign, a, b, c, Lv in cs:
    D_acc += sign
    n_acc += 1
    if abs(D_acc) > maxD_acc:
        maxD_acc = abs(D_acc)
    while ci < len(h_checkpoints) and ht > h_checkpoints[ci]:
        H_val = h_checkpoints[ci]
        sq = maxD_acc / math.sqrt(n_acc) if n_acc > 0 else 0
        print(f"  {H_val:6d} | {n_acc:6d} | {D_acc:5d} | {maxD_acc:6d} | {sq:7.4f}")
        ci += 1

# Print final
if n_acc > 0:
    sq = maxD_acc / math.sqrt(n_acc) if n_acc > 0 else 0
    print(f"  {H_max:6d} | {n_acc:6d} | {D_acc:5d} | {maxD_acc:6d} | {sq:7.4f}")

# =====================================================================
# G. The block structure — group commas by their dominant pair
# =====================================================================
print(f"\n--- G. Block structure: commas grouped by dominant pair ---")

# For each comma (a,b,c), the "dominant pair" = the pair (i,j) with
# the smallest |a_i*log p_i + a_j*log p_j| — the pair that nearly cancels
blocks = {'23': [], '25': [], '35': [], 'mixed': []}
for ht, sign, a, b, c, Lv in cs:
    lag23 = abs(a*LOG2 + b*LOG3)
    lag25 = abs(a*LOG2 + c*LOG5)
    lag35 = abs(b*LOG3 + c*LOG5)
    min_lag = min(lag23, lag25, lag35)
    if min_lag == lag23:
        blocks['23'].append((ht, sign, a, b, c))
    elif min_lag == lag25:
        blocks['25'].append((ht, sign, a, b, c))
    else:
        blocks['35'].append((ht, sign, a, b, c))

for key in ['23', '25', '35']:
    bl = blocks[key]
    if bl:
        signed_sum = sum(s for _, s, _, _, _ in bl)
        print(f"  pair {key}: {len(bl)} commas, signed sum = {signed_sum}")

# Per-block signed sums
print(f"\n  Per-block contribution to D:")
total_abs = 0
for key in ['23', '25', '35']:
    bl = sorted(blocks[key])
    if not bl:
        continue
    # Accumulate within each block
    D_block = 0
    max_block = 0
    for _, s, _, _, _ in bl:
        D_block += s
        if abs(D_block) > max_block:
            max_block = abs(D_block)
    total_abs += max_block
    print(f"    {key}: max|D_block| = {max_block}, final D_block = {D_block}")

print("    Sum of per-block max|D| = %d vs global max|D| = %d" % (total_abs, maxD))
if maxD > 0:
    print("    Ratio: %.2f" % (float(total_abs) / float(maxD)))

# =====================================================================
# H. The parity structure within the dominant-pair blocks
# =====================================================================
print(f"\n--- H. Parity within blocks ---")
for key in ['23', '25', '35']:
    bl = sorted(blocks[key])
    if len(bl) < 5:
        continue
    n_pos = sum(1 for _, s, _, _, _ in bl if s > 0)
    n_neg = len(bl) - n_pos
    print(f"  {key}: {n_pos} positive, {n_neg} negative, balance = {n_pos - n_neg}")

# Save
results = {
    'N': int(N), 'H_max': int(H_max), 'maxD': int(maxD), 'final_D': int(D),
    'n_jumps': int(len(jumps)),
    'jumps': [(int(a), int(b), int(c), int(d)) for _, _, d, _, a, b, c, _ in jumps],
    'blocks': {str(k): int(len(v)) for k, v in blocks.items()},
}
with open('_out/138_ostrowski_s3.json', 'w') as f:
    json.dump(results, f, indent=2)
print("\n[JSON -> _out/138_ostrowski_s3.json]")
