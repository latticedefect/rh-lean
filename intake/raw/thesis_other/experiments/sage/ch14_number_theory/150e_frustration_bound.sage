#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
150e_frustration_bound.sage — THE FRUSTRATION-BOUND TEST

Does the per-shell |D_shell| scale with the geometric frustration?
Does the anti-correlation relate to the projection angles?
Does the cosmohedron face count connect to the shell bound?

TEST AT |S| = 2, 3, 4:
  - Compute best-approximation shells at each |S|
  - Measure max|D_shell| at each |S|
  - Compute the anti-correlation structure at each |S|
  - Compare to: b=7 (frustration), projection angles, cosmohedron data

The data decides. No baked conclusions.
"""
import math, json, bisect

LOG_ALL = [math.log(p) for p in (2, 3, 5, 7, 11, 13)]
U = 0.5

def commas_full(k, H):
    LOG = LOG_ALL[:k]
    out = []
    def rec(i, ht, Lv, avec):
        if i == k:
            if ht > 0 and 0 < abs(Lv) <= U:
                coset = tuple(a % 2 for a in avec)
                sign = 1 if (sum(avec) % 2 == 0) else -1
                out.append((ht, sign, coset, Lv))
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

def shell_analysis(k, H):
    """Full shell analysis at |S|=k, H_max=H."""
    cs = commas_full(k, H)
    cs.sort()
    N = len(cs)
    if N < 10:
        return None

    # Shell boundaries from best approximations
    bav = sorted(cs, key=lambda x: abs(x[3]))
    seen_ht = set()
    bounds = [0.0]
    for item in bav:
        hr = round(item[0], 6)
        if hr not in seen_ht and hr > 1.0:
            seen_ht.add(hr)
            bounds.append(item[0])
        if len(bounds) > 100:
            break
    bounds.sort()
    bounds.append(H + 1)

    # Per-shell analysis
    n_cosets = 2**k
    def complement(c):
        return tuple((1 - x) % 2 for x in c)

    # Build complementary pairs
    all_cosets = [tuple((i >> j) & 1 for j in range(k)) for i in range(n_cosets)]
    pairs = []
    seen_pairs = set()
    for c in all_cosets:
        cb = complement(c)
        key = tuple(sorted([c, cb]))
        if key not in seen_pairs:
            seen_pairs.add(key)
            even_c = c if sum(c) % 2 == 0 else cb
            odd_c = cb if sum(c) % 2 == 0 else c
            pairs.append((even_c, odd_c))

    ci = 0
    shell_data = []
    for si in range(len(bounds) - 1):
        h_lo, h_hi = bounds[si], bounds[si + 1]
        shell_commas = []
        while ci < N and cs[ci][0] <= h_hi:
            if cs[ci][0] > h_lo:
                shell_commas.append(cs[ci])
            ci += 1
        if len(shell_commas) < 2:
            continue

        cpop = {}
        for _, _, co, _ in shell_commas:
            cpop[co] = cpop.get(co, 0) + 1

        D_shell = sum(s for _, s, _, _ in shell_commas)
        pair_contribs = []
        for even_c, odd_c in pairs:
            ne = cpop.get(even_c, 0)
            no = cpop.get(odd_c, 0)
            pair_contribs.append(ne - no)

        shell_data.append({
            'n': len(shell_commas), 'D': int(D_shell),
            'pairs': [int(p) for p in pair_contribs],
        })

    return {
        'k': k, 'H': H, 'N': N, 'n_shells': len(shell_data),
        'n_pairs': len(pairs), 'shells': shell_data, 'pairs': pairs,
    }

print("=" * 72)
print("150e: FRUSTRATION-BOUND TEST across |S| = 2, 3, 4")
print("=" * 72)

results = {}

for k, H in [(2, 60), (3, 60), (4, 30)]:
    print("\n" + "-" * 72)
    print("  |S| = %d, H = %d, primes = %s" % (k, H, [2,3,5,7][:k]))
    print("-" * 72)

    r = shell_analysis(k, H)
    if r is None:
        print("  Too few commas")
        continue

    print("  N = %d, shells = %d, pairs = %d" % (r['N'], r['n_shells'], r['n_pairs']))

    # Max |D_shell|
    max_Dshell = max(abs(s['D']) for s in r['shells'])
    shell_Ds = [abs(s['D']) for s in r['shells']]

    # Global max|D|
    D_run = 0
    maxD = 0
    for s in r['shells']:
        D_run += s['D']
        if abs(D_run) > maxD:
            maxD = abs(D_run)

    print("  max|D_shell| = %d" % max_Dshell)
    print("  global max|D| = %d" % maxD)

    # Anti-correlation matrix
    n_pairs = r['n_pairs']
    n_sh = r['n_shells']
    if n_pairs > 1 and n_sh > 5:
        print("\n  Anti-correlation matrix (pair i vs pair j across shells):")
        corr_matrix = []
        for pi in range(n_pairs):
            row = []
            for pj in range(n_pairs):
                agree = sum(1 for s in r['shells'] if s['pairs'][pi] * s['pairs'][pj] > 0)
                disagree = sum(1 for s in r['shells'] if s['pairs'][pi] * s['pairs'][pj] < 0)
                total = agree + disagree
                corr = float(agree - disagree) / float(total) if total > 0 else 0
                row.append(corr)
            corr_matrix.append(row)
            print("    pair%d: %s" % (pi, ['%+.3f' % c for c in row]))

        # Find the strongest anti-correlations
        anti_corrs = []
        for pi in range(n_pairs):
            for pj in range(pi+1, n_pairs):
                anti_corrs.append((corr_matrix[pi][pj], pi, pj))
        anti_corrs.sort()
        print("\n  Strongest anti-correlations:")
        for corr, pi, pj in anti_corrs[:3]:
            print("    pair%d x pair%d = %.4f" % (pi, pj, corr))

    # Cancellation ratio
    cancel_ratios = []
    for s in r['shells']:
        total_abs = sum(abs(p) for p in s['pairs'])
        if total_abs > 0:
            cancel_ratios.append(float(abs(s['D'])) / float(total_abs))

    mean_cr = sum(cancel_ratios) / len(cancel_ratios) if cancel_ratios else 0
    print("\n  Cancellation ratio |D_shell|/sum|pairs|:")
    print("    mean = %.4f, median = %.4f" %
          (mean_cr, sorted(cancel_ratios)[len(cancel_ratios)//2]))

    # Compare to framework integers
    print("\n  COMPARISONS:")
    print("    max|D_shell| = %d" % max_Dshell)
    print("    n_pairs = %d (= k(k-1)/2)" % n_pairs)
    print("    max|D_shell| / n_pairs = %.2f" % (float(max_Dshell) / float(n_pairs)))
    if k == 3:
        print("    max|D_shell| / b = %.2f (b = 7)" % (float(max_Dshell) / 7.0))
    print("    max|D_shell| / k = %.2f" % (float(max_Dshell) / float(k)))
    print("    max|D| / max|D_shell| = %.2f" % (float(maxD) / float(max_Dshell)))

    # The projection angles: cos(angle between log-vectors of each pair)
    if k >= 2:
        LOG = LOG_ALL[:k]
        norm = math.sqrt(sum(l**2 for l in LOG))
        print("\n  Projection angles (log(pi)/||log||):")
        for i in range(k):
            print("    p=%d: log(p)/||log|| = %.6f" % ([2,3,5,7][i], LOG[i]/norm))

    results['S%d' % k] = {
        'k': int(k), 'H': int(H), 'N': int(r['N']),
        'n_shells': int(r['n_shells']), 'n_pairs': int(n_pairs),
        'max_Dshell': int(max_Dshell), 'global_maxD': int(maxD),
        'mean_cancel_ratio': float(mean_cr),
    }

# =====================================================================
# THE ACROSS-S TABLE
# =====================================================================
print("\n" + "=" * 72)
print("THE ACROSS-S TABLE — frustration bound")
print("=" * 72)

print("\n  k | pairs | max|D_sh| | max|D| | mDsh/pairs | cancel_ratio | cosmo_total")
print("  --+-------+----------+--------+------------+--------------+------------")

cosmo_totals = {2: 3, 3: 21, 4: 231}
for key in sorted(results.keys()):
    r = results[key]
    k = r['k']
    ct = cosmo_totals.get(k, '?')
    print("  %d | %5d | %8d | %6d | %10.2f | %12.4f | %s" %
          (k, r['n_pairs'], r['max_Dshell'], r['global_maxD'],
           float(r['max_Dshell']) / float(r['n_pairs']),
           r['mean_cancel_ratio'], ct))

print("\n  Read the table.")

with open('_out/150e_frustration_bound.json', 'w') as f:
    json.dump(results, f, indent=2, default=str)
print("\n[JSON -> _out/150e_frustration_bound.json]")
