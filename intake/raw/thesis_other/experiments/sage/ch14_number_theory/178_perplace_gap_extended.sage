#!/usr/bin/env sage
"""
Receipt 178: EXTEND 156's per-place gap to k=2..30

156 computed log P(k)/k = Σ -log||γ_i/2|| / k for k=2..9.
Crossed the 1.745 threshold at k=8 (1.809).
k=9 (p=23 = first cascade prime enters S) dipped to 1.800.

THIS RECEIPT: push to k=30 (p=127) and track:
  - Does log P/k keep rising, stabilize, or fall?
  - What happens at each cascade prime entry (p=23,67,107,167)?
  - What happens at each φ-closure prime entry (p=5,11,47)?
  - The incremental per-place cost of each new prime
"""

import math

if __name__ == '__main__':
    from mpmath import mp, mpf, log as mlog
    mp.dps = 50

    print("=" * 74)
    print("RECEIPT 178 — PER-PLACE GAP EXTENDED TO k=30")
    print("=" * 74)

    THRESH = 1.745
    cascade_set = {23, 67, 107, 167}
    closure_set = {5, 11, 47, 109, 167, 271, 283, 293, 487, 733, 911, 1021}

    def frac_dist(x):
        x = float(x)
        return abs(x - round(x))

    print("\n  %3s  %5s  %10s  %10s  %10s  %8s  %8s  %10s" %
          ("k", "p_k", "min||g/2||", "log P(k)", "logP/k", "thresh", "increm", "tag"))
    print("  " + "-" * 78)

    logP = 0.0
    prev_logP = 0.0

    for k in range(2, 31):
        pl = [nth_prime(i+1) for i in range(k)]
        pk = pl[-1]
        Lpk = float(mlog(mpf(pk)))

        # γ_i = log(p_k/p_i)/log(p_k) for i < k
        gammas = [float(mlog(mpf(pk)/mpf(pl[i]))) / Lpk for i in range(k-1)]
        dists = [frac_dist(g / 2.0) for g in gammas]
        mind = min(dists)

        logP = sum(-math.log(d) for d in dists)
        increment = logP - prev_logP if k > 2 else logP
        prev_logP = logP

        tags = []
        if pk in cascade_set:
            tags.append("CASCADE")
        if pk in closure_set:
            tags.append("CLOSURE")

        # Check if ANY prime in S is cascade/closure
        n_casc_in_S = len([p for p in pl if p in cascade_set])
        n_clos_in_S = len([p for p in pl if p in closure_set])
        if n_casc_in_S > 0 and "CASCADE" not in tags:
            tags.append("(casc×%d)" % n_casc_in_S)
        if n_clos_in_S > 0 and "CLOSURE" not in tags:
            tags.append("(clos×%d)" % n_clos_in_S)

        flag = "BEATS" if logP < THRESH * k else "loses"
        tag_str = " ".join(tags) if tags else ""

        print("  %3d  %5d  %10.6f  %10.4f  %10.4f  %8.3f  %8.3f  %s %s" %
              (k, pk, mind, logP, logP/k, THRESH*k, increment, flag, tag_str))

    # Summary
    print("\n  === SUMMARY ===\n")
    print("  Cascade primes enter S at: k=9 (p=23), k=19 (p=67)")
    print("  Closure primes enter S at: k=3 (p=5), k=5 (p=11), k=15 (p=47)")
    print("  Threshold: log P(k)/k < 1.745 needed")

    print("\nDONE")
