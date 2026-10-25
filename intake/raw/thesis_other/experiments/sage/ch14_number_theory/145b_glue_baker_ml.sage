#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
145b_glue_baker_ml.sage — THE GLUE SHOT (clean rewrite)

Compute Baker's effective separation constants, the ETK discrepancy
bounds, and the measured block constants — then LET THE DATA SPEAK.
No baked conclusions. The numbers decide.
"""
import math, json

print("=" * 72)
print("145b: Baker + ETK + measured block constants — the data")
print("=" * 72)

primes_all = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

# =====================================================================
# A. Baker/Matveev effective separation at each |S|
# =====================================================================
print("\n--- A. Baker/Matveev separation constants ---")
print("  Matveev 2000: |Lambda| >= exp(-B_k * (1 + log B))")
print("  B_k = 1.4 * 30^{k+3} * k^{4.5} * prod(log p_i)")
print()

bk_data = []
for k in range(2, 8):
    ps = primes_all[:k]
    prod_lp = 1.0
    for p in ps:
        prod_lp *= math.log(p)
    Bk = 1.4 * (30.0**(k+3)) * (k**4.5) * prod_lp
    bk_data.append({'k': k, 'primes': list(ps), 'prod_log_p': prod_lp,
                    'Bk': Bk, 'log10_Bk': math.log10(Bk)})

print("  k | primes          | prod(log p) | B_k          | log10(B_k)")
print("  --+-----------------+-------------+--------------+----------")
for d in bk_data:
    pstr = ','.join(str(p) for p in d['primes'])
    print("  %d | {%-15s} | %11.4f | %12.4e | %9.2f" %
          (d['k'], pstr, d['prod_log_p'], d['Bk'], d['log10_Bk']))

# Growth ratios
print("\n  Growth ratios B_{k+1}/B_k:")
for i in range(1, len(bk_data)):
    r = bk_data[i]['Bk'] / bk_data[i-1]['Bk']
    print("    B_%d/B_%d = %.1f" % (bk_data[i]['k'], bk_data[i-1]['k'], r))

# =====================================================================
# B. The ETK discrepancy bound at each |S| (the naive product form)
# =====================================================================
print("\n--- B. ETK discrepancy bound (naive product form) ---")
print("  ETK: disc(N) <= C_ETK * (log N)^{k-1}")
print("  Naive C_ETK ~ prod over k*(k-1)/2 pairs of per-pair CF quality")
print()

# For each pair (p_i, p_j), the CF of log(p_i)/log(p_j) has partial
# quotients. The per-pair Ostrowski constant ~ max partial quotient
# encountered. Compute the first 30 CF partial quotients for each pair.

from sage.all import continued_fraction, RealField
RR200 = RealField(200)

pair_data = []
for k in range(2, 7):
    ps = primes_all[:k]
    pairs = []
    for i in range(k):
        for j in range(i+1, k):
            theta = RR200(log(RR200(ps[i]))) / RR200(log(RR200(ps[j])))
            cf = continued_fraction(theta)
            pqs = [int(cf.quotient(n)) for n in range(30)]
            max_pq = max(pqs[1:20])  # skip a_0, use first 20
            sum_pq = sum(pqs[1:20])
            pairs.append({
                'i': ps[i], 'j': ps[j],
                'theta': float(theta),
                'first_pqs': pqs[:15],
                'max_pq_20': max_pq,
                'sum_pq_20': sum_pq,
            })
    n_pairs = k*(k-1)//2
    max_over_pairs = max(p['max_pq_20'] for p in pairs)
    product_max = 1
    for p in pairs:
        product_max *= p['max_pq_20']

    pair_data.append({
        'k': k, 'n_pairs': n_pairs, 'pairs': pairs,
        'max_over_pairs': max_over_pairs,
        'product_max_pq': product_max,
    })

print("  Per-pair CF partial quotients (first 15):")
for pd in pair_data:
    if pd['k'] <= 4:  # only print detail for small k
        for p in pd['pairs']:
            print("    log(%d)/log(%d) = %.6f: PQs = %s" %
                  (p['i'], p['j'], p['theta'], p['first_pqs']))
    print("  k=%d: %d pairs, max PQ = %d, product of max PQs = %d" %
          (pd['k'], pd['n_pairs'], pd['max_over_pairs'], pd['product_max_pq']))

# =====================================================================
# C. The MEASURED block constants from 135/142
# =====================================================================
print("\n--- C. Measured block constants C(S) = max|D|/log(H)^{k-1} ---")
print("  (from receipts 135 at H=20 matched, and 142 at max H)")
print()

# Re-derive from the actual data files if available, otherwise use saved values
measured = []
try:
    with open('_out/135_s_uniformity_v2.json') as f:
        d135 = json.load(f)
    for key in sorted(d135.keys()):
        rows = d135[key]
        if not isinstance(rows, list):
            continue
        k_val = int(key.replace('S', ''))
        # Find H=20 row
        h20 = [r for r in rows if r['H'] == 20 or r['H'] == '20']
        # Find max-H row
        max_h_row = max(rows, key=lambda r: int(r['H']))
        if h20:
            r20 = h20[0]
            measured.append({
                'k': k_val,
                'CS_H20': float(r20['C_S']),
                'CS_maxH': float(max_h_row['C_S']),
                'maxH': int(max_h_row['H']),
                'N_maxH': int(max_h_row['N']),
                'maxD_maxH': int(max_h_row['maxD']),
            })
except Exception as e:
    print("  (could not load 135 data: %s; using saved values)" % e)
    measured = [
        {'k': 2, 'CS_H20': 1.335, 'CS_maxH': 1.465, 'maxH': 60, 'N_maxH': 78, 'maxD_maxH': 6},
        {'k': 3, 'CS_H20': 0.669, 'CS_maxH': 1.470, 'maxH': 40, 'N_maxH': 990, 'maxD_maxH': 20},
        {'k': 4, 'CS_H20': 0.893, 'CS_maxH': 0.813, 'maxH': 30, 'N_maxH': 4704, 'maxD_maxH': 32},
        {'k': 5, 'CS_H20': 0.795, 'CS_maxH': 0.922, 'maxH': 24, 'N_maxH': 11016, 'maxD_maxH': 94},
    ]

# Add 142's deep |S|=4 data
try:
    with open('_out/142_s4_deep_trajectory.json') as f:
        d142 = json.load(f)
    rows142 = d142['rows']
    last = rows142[-1]
    # Update the k=4 entry with deeper data
    for m in measured:
        if m['k'] == 4:
            m['CS_maxH_deep'] = float(last['C_S'])
            m['maxH_deep'] = int(last['H'])
            m['N_deep'] = int(last['N'])
            m['maxD_deep'] = int(last['maxD'])
except:
    pass

print("  k | C(S) H=20 | C(S) max H | max H |     N | max|D|")
print("  --+-----------+------------+-------+-------+-------")
for m in measured:
    print("  %d | %9.4f | %10.4f | %5d | %5d | %5d" %
          (m['k'], m['CS_H20'], m['CS_maxH'], m['maxH'], m['N_maxH'], m['maxD_maxH']))
    if 'CS_maxH_deep' in m:
        print("    |           | %10.4f | %5d | %5d | %5d  (142 deep)" %
              (m['CS_maxH_deep'], m['maxH_deep'], m['N_deep'], m['maxD_deep']))

# =====================================================================
# D. THE COMPARISON — naive ETK bound vs measured
# =====================================================================
print("\n--- D. Naive ETK product bound vs measured C(S) ---")
print()

print("  k | measured C(S) | naive prod(max PQ) | ratio meas/naive")
print("  --+---------------+--------------------+-----------------")
for pd in pair_data:
    k = pd['k']
    m = [x for x in measured if x['k'] == k]
    if m:
        cs_meas = m[0]['CS_H20']
        naive = pd['product_max_pq']
        ratio = cs_meas / naive if naive > 0 else float('nan')
        print("  %d | %13.4f | %18d | %15.6f" % (k, cs_meas, naive, ratio))

# =====================================================================
# E. THE LATTICE CORRELATION — how much do the per-pair CFs interfere?
# =====================================================================
print("\n--- E. Lattice correlations: per-pair independence test ---")
print("  If the pairs were independent, C(S) ~ product of per-pair C(2)")
print("  If correlated, C(S) << product")
print()

# The per-pair C(2) (from |S|=2 data): C(2) ~ 1.0-1.5 for each pair
# The product of k*(k-1)/2 copies of C(2) ~ 1.2 would be:
C2_typical = 1.2  # a round number from the measured range
print("  Using typical per-pair C(2) ~ %.1f:" % C2_typical)
print("  k | n_pairs | C(2)^{n_pairs} (indep) | measured C(S) | correlation factor")
print("  --+---------+------------------------+---------------+-------------------")
for m in measured:
    k = m['k']
    n_pairs = k*(k-1)//2
    indep = C2_typical ** n_pairs
    corr_factor = m['CS_H20'] / indep if indep > 0 else float('nan')
    print("  %d | %7d | %22.4f | %13.4f | %17.6f" %
          (k, n_pairs, indep, m['CS_H20'], corr_factor))

# =====================================================================
# F. The growth question — does C(S) grow with S at all?
# =====================================================================
print("\n--- F. C(S) vs k: the raw trajectory ---")
print()
cs_h20 = [m['CS_H20'] for m in measured]
ks = [m['k'] for m in measured]
print("  k:    %s" % '  '.join('%6d' % k for k in ks))
print("  C(S): %s" % '  '.join('%6.3f' % c for c in cs_h20))
print()
if len(cs_h20) >= 2:
    # Linear fit log(C(S)) vs k
    from sage.all import var, find_fit
    # Just report the trend manually
    slope = (cs_h20[-1] - cs_h20[0]) / (ks[-1] - ks[0])
    print("  Linear slope (C(S) vs k): %.4f" % slope)
    print("  Mean C(S): %.4f" % (sum(cs_h20)/len(cs_h20)))
    print("  Std C(S):  %.4f" % (sum((c - sum(cs_h20)/len(cs_h20))**2
                                      for c in cs_h20) / len(cs_h20))**0.5)
    print()
    if abs(slope) < 0.1:
        print("  The slope is NEAR ZERO — C(S) is FLAT across k=2-5.")
    elif slope > 0.1:
        print("  The slope is POSITIVE — C(S) grows with k.")
    else:
        print("  The slope is NEGATIVE — C(S) falls with k.")

# =====================================================================
# G. THE RAW DATA TABLE (for Tom to read directly)
# =====================================================================
print("\n" + "=" * 72)
print("G. EVERYTHING ON ONE TABLE")
print("=" * 72)
print()
print("  k | C_meas | prod_maxPQ | C_indep | corr_fac | log10(Bk) | growth_Bk")
print("  --+--------+------------+---------+----------+-----------+----------")
for i, pd in enumerate(pair_data):
    k = pd['k']
    m = [x for x in measured if x['k'] == k]
    if not m:
        continue
    cs = m[0]['CS_H20']
    naive = pd['product_max_pq']
    n_pairs = k*(k-1)//2
    indep = C2_typical ** n_pairs
    corr = cs / indep if indep > 0 else 0
    bk = [b for b in bk_data if b['k'] == k]
    lb = bk[0]['log10_Bk'] if bk else 0
    gr = bk_data[i+1]['Bk']/bk_data[i]['Bk'] if i+1 < len(bk_data) else 0
    print("  %d | %6.3f | %10d | %7.3f | %8.5f | %9.1f | %9.1f" %
          (k, cs, naive, indep, corr, lb, gr))

print()
print("  Read the table. The data speaks.")

# Save (with string keys for JSON compatibility)
results = {
    'baker': [{'k': d['k'], 'Bk': d['Bk'], 'log10_Bk': d['log10_Bk']}
              for d in bk_data],
    'pairs': [{'k': pd['k'], 'n_pairs': pd['n_pairs'],
               'product_max_pq': int(pd['product_max_pq']),
               'max_pq': int(pd['max_over_pairs'])}
              for pd in pair_data],
    'measured': measured,
}
with open('_out/145b_glue_baker_ml.json', 'w') as f:
    json.dump(results, f, indent=2, default=str)
print("\n[JSON -> _out/145b_glue_baker_ml.json]")
