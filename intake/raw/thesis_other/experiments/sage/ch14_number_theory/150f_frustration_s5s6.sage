#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
150f_frustration_s5s6.sage — EXTEND THE FRUSTRATION BOUND TO |S|=5,6

150e found max|D_shell|/n_pairs = 2.50 at |S|=3 AND |S|=4.
Does this ratio hold at |S|=5 (15 pairs) and |S|=6 (21 pairs)?

Uses MITM for enumeration at |S|=5,6.
The shell decomposition uses best-approximation vectors as boundaries.
"""
import math, json, bisect, time

LOG_ALL = [math.log(p) for p in (2, 3, 5, 7, 11, 13)]
U = 0.5

def halfvecs(idx, H):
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

def commas_mitm(k, H):
    A = list(range(0, (k+1)//2))
    B = list(range((k+1)//2, k))
    VA = halfvecs(A, H)
    VB = halfvecs(B, H)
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
                out.append((ht, sign, coset, Lv))
    return out

def complement(c, k):
    return tuple((1 - x) % 2 for x in c)

def shell_analysis(k, H):
    t0 = time.time()
    cs = commas_mitm(k, H)
    cs.sort()
    N = len(cs)
    elapsed = time.time() - t0
    if N < 10:
        return None

    # Shell boundaries from best approx (smallest |lag|)
    bav = sorted(cs, key=lambda x: abs(x[3]))
    seen_ht = set()
    bounds = [0.0]
    for item in bav:
        hr = round(item[0], 4)
        if hr not in seen_ht and hr > 1.0:
            seen_ht.add(hr)
            bounds.append(item[0])
        if len(bounds) > 150:
            break
    bounds.sort()
    bounds.append(H + 1)

    # Build complementary pairs
    n_cosets = 2**k
    all_cosets = [tuple((i >> j) & 1 for j in range(k)) for i in range(n_cosets)]
    pairs = []
    seen_pairs = set()
    for c in all_cosets:
        cb = complement(c, k)
        key = tuple(sorted([c, cb]))
        if key not in seen_pairs:
            seen_pairs.add(key)
            even_c = c if sum(c) % 2 == 0 else cb
            odd_c = cb if sum(c) % 2 == 0 else c
            pairs.append((even_c, odd_c))

    # Per-shell analysis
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

    # Compute stats
    max_Dshell = max(abs(s['D']) for s in shell_data) if shell_data else 0
    D_run = 0
    maxD = 0
    for s in shell_data:
        D_run += s['D']
        if abs(D_run) > maxD:
            maxD = abs(D_run)

    cancel_ratios = []
    for s in shell_data:
        total_abs = sum(abs(p) for p in s['pairs'])
        if total_abs > 0:
            cancel_ratios.append(float(abs(s['D'])) / float(total_abs))
    mean_cr = sum(cancel_ratios) / len(cancel_ratios) if cancel_ratios else 0

    return {
        'k': int(k), 'H': int(H), 'N': int(N),
        'n_shells': len(shell_data), 'n_pairs': len(pairs),
        'max_Dshell': int(max_Dshell), 'global_maxD': int(maxD),
        'mean_cancel_ratio': float(mean_cr),
        'time_s': elapsed,
    }

print("=" * 72)
print("150f: FRUSTRATION BOUND at |S| = 5, 6")
print("=" * 72)

results = {}

for k, H in [(5, 24), (6, 20)]:
    print("\n  |S| = %d, H = %d, primes = %s ..." % (k, H, [2,3,5,7,11,13][:k]))
    r = shell_analysis(k, H)
    if r is None:
        print("    too few commas")
        continue
    print("    N = %d, shells = %d, pairs = %d (%.1fs)" %
          (r['N'], r['n_shells'], r['n_pairs'], r['time_s']))
    print("    max|D_shell| = %d" % r['max_Dshell'])
    print("    global max|D| = %d" % r['global_maxD'])
    print("    max|D_shell| / n_pairs = %.4f" %
          (float(r['max_Dshell']) / float(r['n_pairs'])))
    print("    cancel ratio = %.4f" % r['mean_cancel_ratio'])
    results['S%d' % k] = r

# Add the 150e data for comparison
prev = {
    2: {'k':2, 'n_pairs':1, 'max_Dshell':2, 'global_maxD':6, 'mean_cancel_ratio':1.0},
    3: {'k':3, 'n_pairs':4, 'max_Dshell':10, 'global_maxD':18, 'mean_cancel_ratio':0.485},
    4: {'k':4, 'n_pairs':8, 'max_Dshell':20, 'global_maxD':30, 'mean_cancel_ratio':0.426},
}

print("\n" + "=" * 72)
print("THE FULL TABLE — |S| = 2 through 6")
print("=" * 72)

print("\n  k | pairs | max|D_sh| | max|D| | mDsh/pairs | cancel_ratio")
print("  --+-------+----------+--------+------------+-------------")
for k in [2, 3, 4, 5, 6]:
    r = results.get('S%d' % k, prev.get(k))
    if r is None:
        continue
    print("  %d | %5d | %8d | %6d | %10.4f | %12.4f" %
          (r['k'], r['n_pairs'], r['max_Dshell'], r['global_maxD'],
           float(r['max_Dshell']) / float(r['n_pairs']),
           r['mean_cancel_ratio']))

print("\n  Read the table. Does max|D_sh|/n_pairs stay at 2.50?")

with open('_out/150f_frustration_s5s6.json', 'w') as f:
    json.dump(results, f, indent=2, default=str)
print("\n[JSON -> _out/150f_frustration_s5s6.json]")
