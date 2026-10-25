#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
149_coset_averaging.sage — THE COSET-AVERAGING TEST

The alternating character chi(v) = (-1)^{sum a_i} is mean-zero on every
coset of 2*Z^k. D(H) = sum chi(v) is therefore a PURE FLUCTUATION — a
sum of 2^k coset-restricted discrepancies.

THE HYPOTHESIS (the proof attack's Step 4):
  Each coset's discrepancy is O(log^{k-1}(H) / 2^{k/2}).
  Summing 2^k cosets: D(H) = O(2^k * log^{k-1}(H) / 2^{k/2})
                             = O(2^{k/2} * log^{k-1}(H))
  But that GROWS with k — that's not bounded.

  CORRECTION: the cosets DON'T add independently. The mean-zero property
  means the SIGNED sum over all cosets is exact — the 2^k coset sums
  cancel pairwise. The effective C_eff = the maximum IMBALANCE across the
  2^k cosets, not the sum.

  THE REFINED HYPOTHESIS: max over cosets of |D_coset(H)| stays O(1)
  as k grows, because the cut-and-project set distributes commas
  EQUALLY across all 2^k cosets (119f's measured 0.2500 x4).

THIS EXPERIMENT: decompose D(H) by coset at |S|=2,3,4 and measure:
  (a) the per-coset D_c(H) at the maximum height
  (b) the per-coset max|D_c| trajectory
  (c) the coset imbalance max|D_c| vs the global max|D|
  (d) the coset population shares (how balanced?)

No baked conclusions. The data decides.
"""
import math, json, bisect

LOG_ALL = [math.log(p) for p in (2, 3, 5, 7, 11, 13)]
U = 0.5

def commas_with_coset(k, H):
    """Enumerate commas at |S|=k with their parity coset label."""
    LOG = LOG_ALL[:k]
    out = []
    def rec(i, ht, Lv, avec):
        if i == k:
            if ht > 0 and 0 < abs(Lv) <= U:
                coset = tuple(a % 2 for a in avec)
                sign = 1 if (sum(avec) % 2 == 0) else -1
                out.append((ht, sign, coset))
            return
        Li = LOG[i]
        rec(i+1, ht, Lv, avec + [0])
        a = 1
        while ht + a*Li <= H:
            rec(i+1, ht + a*Li, Lv + a*Li, avec + [a])
            rec(i+1, ht + a*Li, Lv - a*Li, avec + [-a])
            a += 1
    rec(0, 0.0, 0.0, [])
    return out

# MITM version for k=4,5
def halfvecs_coset(idx, H):
    LOG = [LOG_ALL[i] for i in idx]
    out = []
    def rec(i, ht, Lv, asum, avec):
        if i == len(idx):
            coset = tuple(a % 2 for a in avec)
            out.append((Lv, ht, asum, coset))
            return
        Li = LOG[i]
        rec(i+1, ht, Lv, asum, avec + [0])
        a = 1
        while ht + a*Li <= H:
            rec(i+1, ht + a*Li, Lv + a*Li, asum + a, avec + [a])
            rec(i+1, ht + a*Li, Lv - a*Li, asum - a, avec + [-a])
            a += 1
    rec(0, 0.0, 0.0, 0, [])
    return out

def commas_mitm_coset(k, H):
    A = list(range(0, (k+1)//2))
    B = list(range((k+1)//2, k))
    VA = halfvecs_coset(A, H)
    VB = halfvecs_coset(B, H)
    VB.sort()
    LB = [v[0] for v in VB]
    out = []
    for (La, hA, sA, cA) in VA:
        lo = bisect.bisect_left(LB, -La - U)
        hi = bisect.bisect_right(LB, -La + U)
        for j in range(lo, hi):
            Lb, hB, sB, cB = VB[j]
            ht = hA + hB
            if ht > H:
                continue
            Lv = La + Lb
            if 0 < abs(Lv) <= U:
                sign = 1 if ((sA + sB) % 2 == 0) else -1
                coset = cA + cB
                out.append((ht, sign, coset))
    return out

def get_commas(k, H):
    if k <= 3:
        return commas_with_coset(k, H)
    else:
        return commas_mitm_coset(k, H)

print("=" * 72)
print("149: COSET-AVERAGING TEST — per-coset discrepancy decomposition")
print("=" * 72)

results = {}

for k, H in [(2, 60), (3, 40), (4, 30)]:
    print("\n" + "-" * 72)
    print("  |S| = %d, H = %d, primes = %s" % (k, H, [2,3,5,7,11,13][:k]))
    print("-" * 72)

    cs = get_commas(k, H)
    cs.sort()
    N = len(cs)
    n_cosets = 2**k
    print("  N = %d commas, %d parity cosets" % (N, n_cosets))

    # (a) Per-coset populations
    coset_pops = {}
    for ht, sign, coset in cs:
        coset_pops[coset] = coset_pops.get(coset, 0) + 1

    print("\n  (a) Per-coset populations:")
    pop_values = sorted(coset_pops.values())
    mean_pop = float(N) / float(n_cosets)
    max_dev = max(abs(v - mean_pop) for v in pop_values)
    print("      mean = %.1f, range = [%d, %d], max deviation = %.1f" %
          (mean_pop, min(pop_values), max(pop_values), max_dev))
    print("      max_dev / mean = %.4f" % (max_dev / mean_pop))

    # (b) Per-coset signed sums D_c(H) — accumulate per coset
    coset_D = {}       # running D per coset
    coset_maxD = {}    # max|D| per coset
    global_D = 0
    global_maxD = 0

    for ht, sign, coset in cs:
        # Global
        global_D += sign
        if abs(global_D) > global_maxD:
            global_maxD = abs(global_D)
        # Per coset
        coset_D[coset] = coset_D.get(coset, 0) + sign
        d = abs(coset_D[coset])
        if d > coset_maxD.get(coset, 0):
            coset_maxD[coset] = d

    print("\n  (b) Per-coset max|D_c| and final D_c:")
    coset_list = sorted(coset_maxD.keys())
    max_coset_maxD = 0
    for c in coset_list:
        md = coset_maxD[c]
        fd = coset_D.get(c, 0)
        if md > max_coset_maxD:
            max_coset_maxD = md
        if n_cosets <= 16:
            print("      coset %s: max|D_c| = %d, final D_c = %d" % (c, md, fd))

    print("\n  (c) COMPARISON:")
    print("      global max|D| = %d" % global_maxD)
    print("      max over cosets of max|D_c| = %d" % max_coset_maxD)
    print("      sum of per-coset max|D_c| = %d" %
          sum(coset_maxD.values()))
    print("      ratio max_coset / global = %.3f" %
          (float(max_coset_maxD) / float(global_maxD)))

    # (d) The normalized per-coset C_eff
    logH_power = math.log(H) ** (k-1) if k > 1 else 1.0
    global_CS = float(global_maxD) / logH_power
    max_coset_CS = float(max_coset_maxD) / logH_power
    print("\n  (d) Normalized block constants:")
    print("      global C(S) = max|D| / log(H)^{k-1} = %.4f" % global_CS)
    print("      max coset C_c = max(max|D_c|) / log(H)^{k-1} = %.4f" % max_coset_CS)
    print("      ratio = %.3f" % (max_coset_CS / global_CS))

    # (e) The hypothesis test: does max_coset_CS fall with 1/sqrt(n_cosets)?
    predicted_reduction = 1.0 / math.sqrt(n_cosets)
    actual_reduction = max_coset_CS / global_CS if global_CS > 0 else 0
    print("\n  (e) HYPOTHESIS TEST:")
    print("      predicted reduction (1/sqrt(2^k)): %.4f" % predicted_reduction)
    print("      actual max_coset / global: %.4f" % actual_reduction)
    print("      ratio actual/predicted: %.4f" %
          (actual_reduction / predicted_reduction if predicted_reduction > 0 else 0))

    results['S%d' % k] = {
        'k': int(k), 'H': int(H), 'N': int(N), 'n_cosets': int(n_cosets),
        'global_maxD': int(global_maxD), 'global_CS': global_CS,
        'max_coset_maxD': int(max_coset_maxD), 'max_coset_CS': max_coset_CS,
        'pop_mean': mean_pop, 'pop_max_dev': max_dev,
        'reduction_predicted': predicted_reduction,
        'reduction_actual': actual_reduction,
    }

# =====================================================================
# THE ACROSS-S TABLE
# =====================================================================
print("\n" + "=" * 72)
print("THE ACROSS-S TABLE — the data on the coset-averaging hypothesis")
print("=" * 72)

print("\n  k | 2^k | global C(S) | max coset C_c | reduction | pred 1/sq(2^k)")
print("  --+-----+-------------+---------------+-----------+--------------")
for key in sorted(results.keys()):
    r = results[key]
    print("  %d | %3d | %11.4f | %13.4f | %9.4f | %13.4f" %
          (r['k'], r['n_cosets'], r['global_CS'], r['max_coset_CS'],
           r['reduction_actual'], r['reduction_predicted']))

print("\n  Read the table. Does the reduction track 1/sqrt(2^k)?")

with open('_out/149_coset_averaging.json', 'w') as f:
    json.dump(results, f, indent=2, default=str)
print("\n[JSON -> _out/149_coset_averaging.json]")
