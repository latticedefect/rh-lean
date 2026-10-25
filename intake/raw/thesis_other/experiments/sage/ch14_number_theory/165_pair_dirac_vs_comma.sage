#!/usr/bin/env sage
"""
Receipt 165: Connect the per-pair CF Dirac biases (164b) to the comma
discrepancy structure (138/149b/150e).

Explore freely — don't force a conclusion. What does the data show?

A. At |S|=3 (S={2,3,5}): three pairs. Compute D(H) decomposed by
   which pair's log-ratio dominates each comma. Compare signed sums
   per dominant pair with that pair's Dirac bias.

B. At |S|=4 (S={2,3,5,7}): six pairs. Same decomposition.

C. Check: do the CF convergent denominators of each pair appear as
   the HEIGHT values where D(H) jumps?

D. The partial quotients as framework constants — are the PQs of
   the dominant pair at each jump the same framework constant that
   labels the jump vector?
"""

import math, json, os

if __name__ == '__main__':

    print("=" * 72)
    print("RECEIPT 165 — PAIR DIRAC vs COMMA STRUCTURE")
    print("=" * 72)

    LOG = {2: math.log(2), 3: math.log(3), 5: math.log(5), 7: math.log(7)}
    U = 0.5

    # Dirac biases from 164b
    dirac_pct = {
        (2,3): 62, (2,5): 39, (2,7): 21,
        (3,5): 29, (3,7): 50, (5,7): 47
    }

    # === A. |S|=3 ===
    print("\n=== A. |S|=3, S={2,3,5}, H<=40 ===")
    primes3 = [2, 3, 5]
    lp3 = [LOG[p] for p in primes3]

    commas3 = []
    for a in range(-50, 51):
        for b in range(-30, 31):
            lag_ab = a * lp3[0] + b * lp3[1]
            c_val = int(math.floor(-lag_ab / lp3[2] + U / lp3[2]))
            actual_lag = lag_ab + c_val * lp3[2]
            if actual_lag > 0 and actual_lag <= U:
                height = abs(a)*lp3[0] + abs(b)*lp3[1] + abs(c_val)*lp3[2]
                if height <= 40:
                    sign = 1 if (a + b + c_val) % 2 == 0 else -1
                    contribs = [abs(a)*lp3[0], abs(b)*lp3[1], abs(c_val)*lp3[2]]
                    dom_idx = contribs.index(max(contribs))
                    # Dominant PAIR = the two primes with largest contributions
                    sorted_contribs = sorted(enumerate(contribs), key=lambda x: -x[1])
                    dom_pair = tuple(sorted([primes3[sorted_contribs[0][0]],
                                            primes3[sorted_contribs[1][0]]]))
                    commas3.append((height, sign, a, b, c_val, dom_pair))

    commas3.sort()
    print(f"  {len(commas3)} commas")

    # Per dominant-pair breakdown
    from collections import defaultdict
    pair_data = defaultdict(lambda: {'count': 0, 'signed': 0, 'pos': 0, 'neg': 0})
    for h, s, a, b, c, dp in commas3:
        pair_data[dp]['count'] += 1
        pair_data[dp]['signed'] += s
        if s > 0: pair_data[dp]['pos'] += 1
        else: pair_data[dp]['neg'] += 1

    print(f"\n  Per dominant-pair:")
    print(f"  {'pair':>8} {'count':>6} {'signed':>7} {'dirac%':>7} {'|signed|/count':>14}")
    for dp in sorted(pair_data.keys()):
        d = pair_data[dp]
        dpct = dirac_pct.get(dp, '?')
        cancel = float(abs(d['signed']) / d['count']) if d['count'] > 0 else 0.0
        print(f"  {str(dp):>8} {d['count']:>6} {d['signed']:>+7} {dpct:>6}% {cancel:>14.4f}")

    # Track D(H) and where it jumps, tagged by dominant pair
    D = 0
    maxD = 0
    jump_pairs = []
    for h, s, a, b, c, dp in commas3:
        D += s
        if abs(D) > maxD:
            maxD = abs(D)
            jump_pairs.append((h, D, dp, a, b, c))

    print(f"\n  max|D| = {maxD}")
    print(f"  Jump table (height, D, dominant pair, vector):")
    for h, d_val, dp, a, b, c in jump_pairs:
        dpct = dirac_pct.get(dp, '?')
        print(f"    h={h:>8.3f} D={d_val:>+4} pair={dp} dirac={dpct}% vec=({a},{b},{c})")

    # === B. |S|=4 ===
    print("\n=== B. |S|=4, S={2,3,5,7}, H<=25 ===")
    primes4 = [2, 3, 5, 7]
    lp4 = [LOG[p] for p in primes4]

    commas4 = []
    for a in range(-30, 31):
        for b in range(-20, 21):
            for c in range(-15, 16):
                lag_abc = a*lp4[0] + b*lp4[1] + c*lp4[2]
                d_val_raw = int(math.floor(-lag_abc / lp4[3] + U / lp4[3]))
                actual_lag = lag_abc + d_val_raw * lp4[3]
                if actual_lag > 0 and actual_lag <= U:
                    height = abs(a)*lp4[0] + abs(b)*lp4[1] + abs(c)*lp4[2] + abs(d_val_raw)*lp4[3]
                    if height <= 25:
                        sign = 1 if (a + b + c + d_val_raw) % 2 == 0 else -1
                        contribs = [abs(a)*lp4[0], abs(b)*lp4[1],
                                    abs(c)*lp4[2], abs(d_val_raw)*lp4[3]]
                        sorted_c = sorted(enumerate(contribs), key=lambda x: -x[1])
                        dom_pair = tuple(sorted([primes4[sorted_c[0][0]],
                                                 primes4[sorted_c[1][0]]]))
                        commas4.append((height, sign, dom_pair))

    commas4.sort()
    print(f"  {len(commas4)} commas")

    pair_data4 = defaultdict(lambda: {'count': 0, 'signed': 0})
    for h, s, dp in commas4:
        pair_data4[dp]['count'] += 1
        pair_data4[dp]['signed'] += s

    print(f"\n  Per dominant-pair:")
    print(f"  {'pair':>8} {'count':>6} {'signed':>7} {'dirac%':>7} {'|signed|/count':>14}")
    for dp in sorted(pair_data4.keys()):
        d = pair_data4[dp]
        dpct = dirac_pct.get(dp, '?')
        cancel = float(abs(d['signed']) / d['count']) if d['count'] > 0 else 0.0
        print(f"  {str(dp):>8} {d['count']:>6} {d['signed']:>+7} {dpct:>6}% {cancel:>14.4f}")

    # === C. CF convergent heights vs jump heights ===
    print("\n=== C. DO JUMP HEIGHTS MATCH CF CONVERGENT SCALES? ===")
    for dp in [(2,3), (2,5), (3,5)]:
        theta = math.log(dp[0]) / math.log(dp[1])
        cf = continued_fraction(log(dp[0])/log(dp[1]))
        conv_heights = []
        for i in range(10):
            try:
                q = int(cf.convergent(i).denominator())
                h_scale = q * math.log(dp[1])  # height ~ q * log(p2)
                conv_heights.append((q, h_scale))
            except: break
        print(f"  Pair {dp}: CF convergent height scales:")
        for q, hs in conv_heights[:6]:
            print(f"    q={q:>6} -> h_scale={hs:>8.2f}")

    # Save
    results = {
        'S3_per_pair': {str(k): v for k, v in pair_data.items()},
        'S3_jumps': [(h, d, str(dp)) for h, d, dp, a, b, c in jump_pairs],
        'S4_per_pair': {str(k): v for k, v in pair_data4.items()},
    }
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, '165_pair_dirac_vs_comma.json'), 'w') as fp:
        json.dump(results, fp, indent=2, default=str)
    print(f"\nSaved to _out/165_pair_dirac_vs_comma.json")
    print("DONE")
