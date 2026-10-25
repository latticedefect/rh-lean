#!/usr/bin/env sage
"""
Receipt 170: The plateau test.

At |S|=2, max|D|=5 over 1.82M commas (receipt 119). The plateau is
between CF convergent jumps. Does max|D| break when the walk reaches
the PQ=23 convergent at denominator ~24727?

At |S|=4, max|D|=54 over 21k commas (receipt 142). Does it break
at larger H?

Also: are the PQs bounded across ALL prime pairs? What's the max PQ
at each pair through 20 CF terms?

A. |S|=2: push to N >> 24727 and see if max|D| breaks past 5
B. |S|=4: push to H=80 and see if max|D| breaks past 54
C. Max PQ at each prime pair through 20 CF terms
D. Cumulative PQ sum at each pair — does it match framework constants?
"""

import math, json, os

if __name__ == '__main__':

    print("=" * 72)
    print("RECEIPT 170 — PLATEAU AND PQ TEST")
    print("=" * 72)

    U = 0.5
    ln2 = math.log(2)
    ln3 = math.log(3)

    # === A. |S|=2: PUSH PAST THE PQ=23 CONVERGENT ===
    print("\n=== A. |S|=2: PUSH PAST PQ=23 CONVERGENT (denom ~24727) ===\n")

    # Need N >> 24727. At |S|=2, comma count ~ H/ln3 ~ 0.91*H.
    # So H ~ 30000 gives N ~ 27000. But the convergent denom 24727
    # is the INDEX in the comma sequence, not H. H ~ 24727 * ln3 ~ 27163.
    # Let's push to H = 30000.

    # Actually the convergent denominators are for the CF of log2/log3.
    # The convergent q_10 = 24727. The HEIGHT at which this convergent
    # matters is h ~ q_10 * ln3 ~ 24727 * 1.099 ~ 27166.
    # And the comma at this convergent has a ~ 24727, b ~ -15601.
    # Height ~ 24727*ln2 + 15601*ln3 ~ 17133 + 17145 = 34278.

    # Let's push to a = 30000
    N_max = 30000
    commas = []
    for a in range(-N_max, N_max + 1):
        b = int(math.floor(-a * ln2/ln3 + U/ln3))
        lag = a * ln2 + b * ln3
        if lag > 0 and lag <= U:
            ht = abs(a)*ln2 + abs(b)*ln3
            sign = 1 if (a + b) % 2 == 0 else -1
            commas.append((ht, int(sign), int(a), int(b)))

    commas.sort()
    N_total = len(commas)
    print("  N_max = %d, total commas = %d" % (N_max, N_total))

    D = 0
    maxD = 0
    jumps = []
    checkpoints = [100, 500, 1000, 5000, 10000, 15000, 20000, 24000, 25000, 26000, 27000]

    print("\n  %8s  %8s  %6s  %6s  %10s  %20s" %
          ("index", "height", "D", "maxD", "maxD/sqrtN", "note"))
    print("  " + "-" * 65)

    for i, (ht, sign, a, b) in enumerate(commas):
        D += sign
        if abs(D) > maxD:
            maxD = abs(D)
            jumps.append((i, ht, D, maxD, a, b))
            print("  %8d  %8.1f  %6d  %6d  %10.4f  JUMP a=%d b=%d" %
                  (i, ht, D, maxD, maxD/math.sqrt(i+1), a, b))
        elif (i+1) in checkpoints:
            print("  %8d  %8.1f  %6d  %6d  %10.4f" %
                  (i, ht, D, maxD, maxD/math.sqrt(i+1)))

    print("\n  Final: N=%d, max|D|=%d, maxD/sqrtN=%.4f" %
          (N_total, maxD, maxD/math.sqrt(N_total)))

    # === B. |S|=4: PUSH TO H=80 ===
    print("\n=== B. |S|=4: PUSH TO H=80 ===\n")

    LOG_P = {2: math.log(2), 3: math.log(3), 5: math.log(5), 7: math.log(7)}
    primes4 = [2, 3, 5, 7]
    lp4 = [LOG_P[p] for p in primes4]

    def enum_commas_4(H_max, R):
        commas = []
        for a in range(-R, R+1):
            ha = abs(a)*lp4[0]
            if ha > H_max: continue
            for b in range(-R, R+1):
                hab = ha + abs(b)*lp4[1]
                if hab > H_max: continue
                for c in range(-R, R+1):
                    habc = hab + abs(c)*lp4[2]
                    if habc > H_max: continue
                    lag_abc = a*lp4[0] + b*lp4[1] + c*lp4[2]
                    d_val = int(math.floor(-lag_abc / lp4[3] + U / lp4[3]))
                    actual_lag = lag_abc + d_val * lp4[3]
                    if actual_lag > 0 and actual_lag <= U:
                        ht = habc + abs(d_val)*lp4[3]
                        if ht <= H_max:
                            sign = 1 if (a + b + c + d_val) % 2 == 0 else -1
                            commas.append((ht, int(sign)))
        commas.sort()
        return commas

    for H in [40, 50, 60, 70, 80]:
        R = int(H / lp4[0]) + 2
        commas4 = enum_commas_4(H, R)
        N4 = len(commas4)
        D4 = 0
        maxD4 = 0
        for ht, sign in commas4:
            D4 += sign
            if abs(D4) > maxD4:
                maxD4 = abs(D4)
        CS = maxD4 / math.log(H)**3
        print("  H=%3d  N=%8d  maxD=%5d  maxD/sqrtN=%.4f  C(S)=%.4f  maxD/54=%.2f" %
              (H, N4, maxD4, maxD4/math.sqrt(N4) if N4 > 0 else 0, CS, maxD4/54.0))

    # === C. MAX PQ AT EACH PRIME PAIR ===
    print("\n=== C. MAX PQ AT EACH PRIME PAIR (20 CF terms) ===\n")
    print("  %8s  %8s  %8s  %30s" % ("pair", "max_PQ", "sum_PQ", "PQs"))
    print("  " + "-" * 70)

    all_pairs = [(2,3), (2,5), (2,7), (3,5), (3,7), (5,7),
                 (2,11), (2,13), (3,11), (3,13), (5,11), (5,13), (7,11), (7,13), (11,13)]
    for p1, p2 in all_pairs:
        cf = continued_fraction(log(p1)/log(p2))
        pqs = []
        for i in range(20):
            try:
                pqs.append(int(cf.quotient(i)))
            except:
                break
        max_pq = max(pqs) if pqs else 0
        sum_pq = sum(pqs)
        pq_str = str(pqs[:12])
        print("  (%2d,%2d)  %8d  %8d  %s" % (p1, p2, max_pq, sum_pq, pq_str))

    # === D. CUMULATIVE PQ SUMS — FRAMEWORK CONSTANTS? ===
    print("\n=== D. CUMULATIVE PQ SUMS ===\n")
    print("  Pair (2,3) cumulative PQ sum at each depth:")
    cf23 = continued_fraction(log(2)/log(3))
    cumul = 0
    for i in range(20):
        try:
            pq = int(cf23.quotient(i))
            cumul += pq
            fw = ""
            if cumul in [3, 4, 5, 7, 11, 12, 13, 14, 15, 17, 23, 29, 47, 48, 50, 54, 102, 120, 137, 144]:
                fw = " <-- FRAMEWORK"
            print("    depth %2d: PQ=%2d  cumul=%4d%s" % (i, pq, cumul, fw))
        except:
            break

    # Save
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, '170_plateau_pq_test.json'), 'w') as fp:
        json.dump({'status': 'complete'}, fp)

    print("\nSaved to _out/170_plateau_pq_test.json")
    print("DONE")
