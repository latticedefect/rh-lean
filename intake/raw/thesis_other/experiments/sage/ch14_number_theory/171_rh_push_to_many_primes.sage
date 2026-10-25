#!/usr/bin/env sage
"""
Receipt 171: Push C(S) to |S|=7,8,9,10.

Uses the PROVEN comma enumeration from 149b (commas_with_coset for
small k, commas_mitm_coset for large k). The SAME code that produced
the verified receipt 142/150e/150f data.

Key: matched H where possible, honest about data thinness.
"""

import math, json, os, time, bisect

if __name__ == '__main__':

    print("=" * 72)
    print("RECEIPT 171 — PUSH C(S) TO MANY PRIMES")
    print("=" * 72)

    LOG_ALL = [math.log(p) for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]]
    PRIMES_ALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    U = 0.5

    # Direct enumeration (from 149b, works for k <= 4)
    def commas_direct(k, H):
        LOG = LOG_ALL[:k]
        out = []
        def rec(i, ht, Lv, asum):
            if i == k:
                if ht > 0 and 0 < abs(Lv) <= U:
                    sign = 1 if (asum % 2 == 0) else -1
                    out.append((ht, sign))
                return
            Li = LOG[i]
            rec(i+1, ht, Lv, asum)
            a = 1
            while ht + a*Li <= H:
                rec(i+1, ht + a*Li, Lv + a*Li, asum + a)
                rec(i+1, ht + a*Li, Lv - a*Li, asum - a)
                a += 1
        rec(0, 0.0, 0.0, 0)
        return out

    # MITM enumeration (from 149b, works for k >= 4)
    def halfvecs(idx, H):
        LOG = [LOG_ALL[i] for i in idx]
        out = []
        def rec(i, ht, Lv, asum):
            if i == len(idx):
                out.append((Lv, ht, asum))
                return
            Li = LOG[i]
            rec(i+1, ht, Lv, asum)
            a = 1
            while ht + a*Li <= H:
                rec(i+1, ht + a*Li, Lv + a*Li, asum + a)
                rec(i+1, ht + a*Li, Lv - a*Li, asum - a)
                a += 1
        rec(0, 0.0, 0.0, 0)
        return out

    def commas_mitm(k, H):
        A = list(range(0, (k+1)//2))
        B = list(range((k+1)//2, k))
        VA = halfvecs(A, H)
        VB = halfvecs(B, H)
        VB.sort()
        LB = [v[0] for v in VB]
        out = []
        for (La, hA, sA) in VA:
            lo = bisect.bisect_left(LB, -La - U)
            hi = bisect.bisect_right(LB, -La + U)
            for j in range(lo, hi):
                Lb, hB, sB = VB[j]
                ht = hA + hB
                if ht > H or ht == 0:
                    continue
                Lv = La + Lb
                if 0 < abs(Lv) <= U:
                    sign = 1 if ((sA + sB) % 2 == 0) else -1
                    out.append((ht, sign))
        return out

    def get_commas(k, H):
        if k <= 3:
            return commas_direct(k, H)
        else:
            return commas_mitm(k, H)

    # Run at each |S| with the largest feasible H
    targets = [
        (2, 200),
        (3, 60),
        (4, 50),
        (5, 24),
        (6, 20),
        (7, 15),
        (8, 12),
        (9, 10),
        (10, 9),
    ]

    print("\n  %4s  %6s  %8s  %6s  %10s  %12s  %8s" %
          ("|S|", "H", "N", "maxD", "maxD/sqrtN", "C(S)", "time_s"))
    print("  " + "-" * 65)

    results = []

    for k, H in targets:
        t0 = time.time()
        commas = get_commas(k, H)
        commas.sort()
        N = len(commas)

        if N == 0:
            print("  %4d  %6d  %8d  NO COMMAS" % (k, H, N))
            continue

        D = 0
        maxD = 0
        for ht, sign in commas:
            D += sign
            if abs(D) > maxD:
                maxD = abs(D)

        elapsed = time.time() - t0
        sqrtN = math.sqrt(N)
        lnH_k = math.log(H)**(k-1) if H > 1 and k > 1 else 1
        CS = float(maxD) / lnH_k if lnH_k > 0 else 0

        print("  %4d  %6d  %8d  %6d  %10.4f  %12.4f  %8.2f" %
              (k, H, N, maxD, maxD/sqrtN, CS, elapsed))

        results.append({
            'k': int(k), 'H': int(H), 'N': int(N),
            'maxD': int(maxD), 'ratio': float(maxD/sqrtN),
            'CS': float(CS), 'final_D': int(D),
            'primes': [int(p) for p in PRIMES_ALL[:k]],
        })

    # Save
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, '171_rh_push.json'), 'w') as fp:
        json.dump(results, fp, indent=2)

    print("\nSaved to _out/171_rh_push.json")
    print("DONE")
