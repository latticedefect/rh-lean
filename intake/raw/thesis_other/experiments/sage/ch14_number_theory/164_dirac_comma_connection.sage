#!/usr/bin/env sage
"""
Receipt 164: Does the Dirac resonance (mod-12 residue) show up in the
comma discrepancy's growth carriers?

The resolvent scan (ch04_substrate/resolvent_full_classified.sage) showed
the mod-12 residue controls the resolvent envelope — Dirac-active primes
(p≡7,11 mod 12) have resolvents near alpha, Dirac-inactive (p≡1,5 mod 12)
have low resolvents.

Question: does the SAME mod-12 structure appear in the comma discrepancy?

OUTPUT: _out/164_dirac_comma_connection.json
"""

import json, os

if __name__ == '__main__':

    print("=" * 72)
    print("RECEIPT 164 — DIRAC RESONANCE IN THE COMMA DISCREPANCY")
    print("=" * 72)

    ln2 = float(log(2))
    ln3 = float(log(3))
    theta = ln2 / ln3
    U = 0.5

    # === A. |S|=2: COMMA JUMPS ===
    print("\n=== A. |S|=2 COMMA JUMPS (S={2,3}) ===")

    N_max = 200000  # reduced from 500k for speed, still covers receipt 119's range
    maxD = 0
    minD = 0
    D = 0
    jumps = []
    n_commas = 0

    # Collect commas with heights, sort by height, then accumulate
    comma_list = []
    for a in range(-N_max, N_max + 1):
        b_val = int(floor(-a * log(2)/log(3) + U/log(3)))
        actual_lag = a * ln2 + b_val * ln3
        if actual_lag > 0 and actual_lag <= U:
            height = abs(a) * ln2 + abs(b_val) * ln3
            sign = (-1)**(a + b_val)
            comma_list.append((height, int(sign), int(a), int(b_val)))

    comma_list.sort(key=lambda x: x[0])
    print(f"  {len(comma_list)} commas, N_max={N_max}")

    D = 0
    maxD_abs = 0
    for h, sign, a, b in comma_list:
        D += sign
        if abs(D) > maxD_abs:
            maxD_abs = abs(D)
            jumps.append({'a': a, 'b': b, 'height': h, 'D': D, 'sign': sign})

    print(f"  max|D| = {maxD_abs}")
    print(f"  {len(jumps)} max|D|-increasing jumps")

    print(f"\n  Jump table:")
    for j in jumps[:20]:
        h = j['height']
        h_int = int(round(h))
        np_val = None
        for delta in range(10):
            if is_prime(int(h_int + delta)):
                np_val = int(h_int + delta); break
            if h_int - delta > 1 and is_prime(int(h_int - delta)):
                np_val = int(h_int - delta); break
        mod12 = np_val % 12 if np_val else None
        dirac = 'DIRAC' if mod12 in [7, 11] else ''
        print(f"    h={h:>10.3f} D={j['D']:>+4} a={j['a']:>7} b={j['b']:>7} "
              f"near_p={np_val} mod12={mod12} {dirac}")

    # === B. CF CONVERGENTS vs MOD-12 ===
    print("\n=== B. CF CONVERGENTS OF log2/log3 vs MOD-12 ===")
    cf = continued_fraction(log(2)/log(3))
    convs = []
    pqs = []
    for i in range(20):
        try:
            c = cf.convergent(i)
            q = int(c.denominator())
            convs.append(q)
            pqs.append(int(cf.quotient(i)))
        except: break

    print(f"  Convergent denominators: {convs}")
    print(f"  Partial quotients: {pqs}")

    dirac_count = 0
    non_dirac_count = 0
    for q in convs:
        if q > 1:
            np_val = None
            for delta in range(5):
                if is_prime(int(q + delta)): np_val = int(q + delta); break
                if q - delta > 1 and is_prime(int(q - delta)): np_val = int(q - delta); break
            mod12 = np_val % 12 if np_val else None
            dirac = 'DIRAC' if mod12 in [7, 11] else ''
            if mod12 in [7, 11]: dirac_count += 1
            elif mod12 is not None: non_dirac_count += 1
            print(f"    q={q:>10} nearest_prime={np_val} mod12={mod12} {dirac}")

    print(f"\n  Dirac-active: {dirac_count}, non-Dirac: {non_dirac_count}")

    # === C. |S|=3: PER-PRIME CANCELLATION ===
    print("\n=== C. |S|=3 PER-PRIME CANCELLATION BY MOD-12 ===")

    primes_S3 = [2, 3, 5]
    lp = [float(log(p)) for p in primes_S3]
    H_max = 40

    from collections import defaultdict
    groups = defaultdict(lambda: {'count': 0, 'signed_sum': 0, 'pos': 0, 'neg': 0})
    n_commas_3 = 0

    for a in range(-50, 51):
        for b in range(-30, 31):
            lag_ab = a * lp[0] + b * lp[1]
            c_val = int(floor(-lag_ab / lp[2] + U / lp[2]))
            actual_lag = lag_ab + c_val * lp[2]
            if actual_lag > 0 and actual_lag <= U:
                height = abs(a)*lp[0] + abs(b)*lp[1] + abs(c_val)*lp[2]
                if height <= H_max:
                    sign = int((-1)**(a + b + c_val))
                    contribs = [abs(a)*lp[0], abs(b)*lp[1], abs(c_val)*lp[2]]
                    dom_idx = contribs.index(max(contribs))
                    dp = primes_S3[dom_idx]
                    groups[dp]['count'] += 1
                    groups[dp]['signed_sum'] += sign
                    if sign > 0: groups[dp]['pos'] += 1
                    else: groups[dp]['neg'] += 1
                    n_commas_3 += 1

    print(f"  {n_commas_3} commas at H<={H_max}")
    print(f"\n  Per-dominant-prime breakdown:")
    for p in primes_S3:
        g = groups[p]
        mod12 = p % 12
        dirac = 'DIRAC' if mod12 in [7, 11] else ''
        print(f"    p={p} mod12={mod12:>2} {dirac:>6}: count={g['count']:>4} "
              f"signed_sum={g['signed_sum']:>+5} pos={g['pos']} neg={g['neg']}")

    # === D. GLOBAL D(H) AT |S|=3 ===
    print("\n=== D. GLOBAL D(H) AT |S|=3 ===")
    commas_3 = []
    for a in range(-50, 51):
        for b in range(-30, 31):
            lag_ab = a * lp[0] + b * lp[1]
            c_val = int(floor(-lag_ab / lp[2] + U / lp[2]))
            actual_lag = lag_ab + c_val * lp[2]
            if actual_lag > 0 and actual_lag <= U:
                height = abs(a)*lp[0] + abs(b)*lp[1] + abs(c_val)*lp[2]
                if height <= H_max:
                    sign = int((-1)**(a + b + c_val))
                    commas_3.append((height, sign))

    commas_3.sort()
    D3 = 0
    maxD3 = 0
    for h, s in commas_3:
        D3 += s
        if abs(D3) > maxD3: maxD3 = abs(D3)
    print(f"  max|D| = {maxD3}, final D = {D3}")

    # Save
    results = {
        'S2_max_D': maxD_abs,
        'S2_n_commas': len(comma_list),
        'S2_n_jumps': len(jumps),
        'convergent_denoms': convs,
        'partial_quotients': pqs,
        'cf_dirac_count': dirac_count,
        'cf_non_dirac_count': non_dirac_count,
        'S3_n_commas': n_commas_3,
        'S3_per_prime': {str(p): dict(groups[p]) for p in primes_S3},
        'S3_max_D': maxD3,
    }

    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, '164_dirac_comma_connection.json'), 'w') as fp:
        json.dump(results, fp, indent=2, default=str)

    print(f"\nSaved to _out/164_dirac_comma_connection.json")
    print("DONE")
