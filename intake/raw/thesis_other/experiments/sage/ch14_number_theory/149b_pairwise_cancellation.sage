#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
149b_pairwise_cancellation.sage — TEST THE TRUE MECHANISM

149 showed: per-coset D_c = the coset POPULATION (sign constant within
each coset). The cancellation is INTER-COSET PAIRWISE: coset c and its
complement c_bar = (1-c_0, 1-c_1, ...) have OPPOSITE signs and nearly
equal populations. D = sum of 2^{k-1} pair imbalances.

THE TEST:
  (a) Verify: coset c and complement c_bar have opposite signs
  (b) Measure the PAIR IMBALANCE delta_c = |N_c - N_c_bar| for each pair
  (c) Track: does max pair imbalance grow with k?
  (d) D = sum of signed pair imbalances — verify this reproduces global D
  (e) Does max|D| come from accumulating O(1) pair imbalances?

If the pair imbalances are O(1) regardless of N and k, then
D = sum of 2^{k-1} bounded terms => |D| <= 2^{k-1} * max_imbalance.
Combined with C(S) = |D|/log(H)^{k-1} ~ O(1): the 2^{k-1} factor
and the log(H)^{k-1} cancel (both grow as functions of k and H).

No conclusions baked in. The data speaks.
"""
import math, json, bisect

LOG_ALL = [math.log(p) for p in (2, 3, 5, 7, 11, 13)]
U = 0.5

def commas_with_coset(k, H):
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

def complement(c):
    return tuple((1 - x) % 2 for x in c)

print("=" * 72)
print("149b: PAIRWISE CANCELLATION TEST")
print("=" * 72)

results = {}

for k, H in [(2, 60), (3, 40), (4, 30), (5, 24)]:
    print("\n" + "-" * 72)
    print("  |S| = %d, H = %d" % (k, H))
    print("-" * 72)

    cs = get_commas(k, H)
    cs.sort()
    N = len(cs)
    n_cosets = 2**k
    n_pairs = n_cosets // 2

    # Count per-coset populations
    coset_pop = {}
    for ht, sign, coset in cs:
        coset_pop[coset] = coset_pop.get(coset, 0) + 1

    # (a) Verify sign structure: even-sum cosets get +1, odd-sum get -1
    print("\n  (a) Sign verification:")
    even_total = sum(coset_pop.get(c, 0) for c in coset_pop if sum(c) % 2 == 0)
    odd_total = sum(coset_pop.get(c, 0) for c in coset_pop if sum(c) % 2 == 1)
    print("      even-sum cosets total: %d" % even_total)
    print("      odd-sum cosets total:  %d" % odd_total)
    print("      global D = even - odd = %d" % (even_total - odd_total))

    # Verify this matches the accumulated D
    D_acc = 0
    maxD_acc = 0
    for ht, sign, coset in cs:
        D_acc += sign
        if abs(D_acc) > maxD_acc:
            maxD_acc = abs(D_acc)
    print("      accumulated D(H) = %d, max|D| = %d" % (D_acc, maxD_acc))

    # (b) Complementary pair imbalances
    print("\n  (b) Complementary pair imbalances:")
    seen = set()
    pair_imbalances = []
    for c in sorted(coset_pop.keys()):
        c_bar = complement(c)
        pair_key = tuple(sorted([c, c_bar]))
        if pair_key in seen:
            continue
        seen.add(pair_key)

        Nc = coset_pop.get(c, 0)
        Nc_bar = coset_pop.get(c_bar, 0)
        # Sign of c: +1 if sum(c) even, -1 if odd
        sign_c = 1 if sum(c) % 2 == 0 else -1
        sign_c_bar = 1 if sum(c_bar) % 2 == 0 else -1
        # The pair's signed contribution to D:
        pair_contrib = sign_c * Nc + sign_c_bar * Nc_bar
        imbalance = abs(Nc - Nc_bar)

        pair_imbalances.append({
            'c': c, 'c_bar': c_bar,
            'Nc': int(Nc), 'Nc_bar': int(Nc_bar),
            'imbalance': int(imbalance),
            'pair_contrib': int(pair_contrib),
            'sign_c': int(sign_c),
        })

        if n_pairs <= 8:
            print("      %s <-> %s: N = %d vs %d, imbalance = %d, contribution = %+d" %
                  (c, c_bar, Nc, Nc_bar, imbalance, pair_contrib))

    max_imbalance = max(p['imbalance'] for p in pair_imbalances)
    mean_imbalance = sum(p['imbalance'] for p in pair_imbalances) / float(len(pair_imbalances))
    sum_pair_contribs = sum(p['pair_contrib'] for p in pair_imbalances)

    print("\n  (c) PAIR IMBALANCE SUMMARY:")
    print("      number of pairs: %d" % n_pairs)
    print("      max imbalance: %d" % max_imbalance)
    print("      mean imbalance: %.2f" % mean_imbalance)
    print("      sum of pair contributions: %d (should = D = %d)" %
          (sum_pair_contribs, D_acc))
    assert sum_pair_contribs == even_total - odd_total

    # (d) ACCUMULATE D by PAIRS ordered by height — the pair-level trajectory
    # Re-accumulate, this time tracking the pair-contribution dynamics
    print("\n  (d) D trajectory via pair accumulation:")

    # For each comma, its contribution to D is its sign.
    # Group by complementary pairs and track which pair each comma belongs to.
    # The max|D| trajectory should be explainable as accumulating bounded pair imbalances.

    # Actually, the trajectory is height-ordered (commas interleaved from all cosets).
    # The question: does the trajectory's max|D| come from a COHERENT run of
    # same-sign pair imbalances, or from individual large imbalances?

    # Count: how many consecutive same-sign pair contributions in the worst run
    # (This needs a different approach — track D at height checkpoints)

    h_checkpoints = [int(H * f) for f in [0.25, 0.5, 0.75, 1.0]]
    D_run = 0
    maxD_run = 0
    ci = 0
    n_run = 0
    for ht, sign, coset in cs:
        D_run += sign
        n_run += 1
        if abs(D_run) > maxD_run:
            maxD_run = abs(D_run)
        if ci < len(h_checkpoints) and n_run >= int(N * [0.25, 0.5, 0.75, 1.0][ci]):
            print("      H ~ %d: D = %+d, max|D| = %d, N = %d" %
                  (ht, D_run, maxD_run, n_run))
            ci += 1

    # (e) The critical number: max|D| / (number of pairs)
    print("\n  (e) KEY RATIO:")
    print("      max|D| / n_pairs = %d / %d = %.4f" %
          (maxD_acc, n_pairs, float(maxD_acc) / float(n_pairs)))
    print("      max|D| / sqrt(n_pairs) = %.4f" %
          (float(maxD_acc) / math.sqrt(n_pairs)))
    print("      max_imbalance / sqrt(N/n_cosets) = %.4f" %
          (float(max_imbalance) / math.sqrt(float(N) / float(n_cosets))))

    results['S%d' % k] = {
        'k': int(k), 'H': int(H), 'N': int(N),
        'n_cosets': int(n_cosets), 'n_pairs': int(n_pairs),
        'global_D': int(D_acc), 'global_maxD': int(maxD_acc),
        'max_imbalance': int(max_imbalance),
        'mean_imbalance': float(mean_imbalance),
        'maxD_over_npairs': float(maxD_acc) / float(n_pairs),
    }

# =====================================================================
# THE ACROSS-S TABLE
# =====================================================================
print("\n" + "=" * 72)
print("THE ACROSS-S TABLE")
print("=" * 72)

print("\n  k | pairs | max_imb | mean_imb | max|D| | mD/pairs | mD/sq(pairs)")
print("  --+-------+---------+----------+--------+----------+-------------")
for key in sorted(results.keys()):
    r = results[key]
    print("  %d | %5d | %7d | %8.2f | %6d | %8.4f | %11.4f" %
          (r['k'], r['n_pairs'], r['max_imbalance'], r['mean_imbalance'],
           r['global_maxD'], r['maxD_over_npairs'], float(r['global_maxD']) / math.sqrt(r['n_pairs'])))

print("\n  Read the table.")

with open('_out/149b_pairwise_cancellation.json', 'w') as f:
    json.dump(results, f, indent=2, default=str)
print("\n[JSON -> _out/149b_pairwise_cancellation.json]")
