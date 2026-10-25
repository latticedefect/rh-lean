#!/usr/bin/env sage
"""
Receipt 166: Comprehensive exploration — cascade, commas, rotation,
binomial structure, phi-closures, and the Kerr throat, all in one script.

Sections:
  A. Cascade dims = C(k+1,2) verification + the step sizes
  B. Comma rotation at |S|=3,4,5 — which pairs dominate each jump
  C. CF convergent scales vs jump heights at each |S|
  D. Phi-closure primes: do they appear as comma vector coordinates?
  E. The resolvent at cascade primes vs generic primes (mod-12 tagged)
  F. Golden factor presence/absence at cascade, closure, particle levels
  G. Pentagonal overflow structure — what happens at |S|=7?
  H. The coset/pair crossover — where does the balance break?
"""

import math, json, os
from collections import defaultdict

if __name__ == '__main__':

    print("=" * 72)
    print("RECEIPT 166 — COMPREHENSIVE CASCADE/COMMA EXPLORATION")
    print("=" * 72)

    LOG = {p: float(log(p)) for p in prime_range(2, 50)}
    U = 0.5
    first_primes = list(prime_range(2, 50))

    # === A. CASCADE DIMS = C(k+1,2) ===
    print("\n=== A. CASCADE + BINOMIAL ===")

    cascade = [(23,3), (67,6), (107,10), (167,15)]
    for p, dim in cascade:
        for k in range(2, 20):
            if binomial(k+1, 2) == dim:
                S_primes = first_primes[:k+1]
                steps_needed = k  # new pairs when (k+1)-th prime enters
                print(f"  p={p:>4} dim={dim:>3} = C({k+1},2)  "
                      f"|S|={k+1} primes={S_primes}  step=+{steps_needed}")
                break

    # Post-167 golden-phi primes
    print("\n  Post-167 golden-phi dims vs C(k+1,2):")
    post_167 = [(191,17), (199,17), (251,22), (383,33), (461,39),
                (499,42), (677,57)]
    for p, dim in post_167:
        # Find closest C(k+1,2)
        for k in range(2, 30):
            if binomial(k+1, 2) >= dim:
                ck = binomial(k+1, 2)
                gap = dim - binomial(k, 2)
                print(f"  p={p:>4} dim={dim:>3}  nearest C({k+1},2)={ck:>4} "
                      f"(gap {dim - ck:>+3})  excess over C({k},2)={gap}")
                break

    # === B. COMMA ROTATION AT |S|=3,4,5 ===
    print("\n=== B. COMMA ROTATION ===")

    for S_size in [3, 4, 5]:
        primes_S = first_primes[:S_size]
        lp = [LOG[p] for p in primes_S]
        H_max = {3: 40, 4: 25, 5: 20}[S_size]

        # Enumerate commas
        commas = []
        ranges = {3: 50, 4: 25, 5: 15}
        R = ranges[S_size]

        def enumerate_commas(depth, partial_a, partial_lag, partial_ht):
            if depth == S_size - 1:
                lag_so_far = partial_lag
                last_lp = lp[depth]
                c_val = int(math.floor(-lag_so_far / last_lp + U / last_lp))
                actual_lag = lag_so_far + c_val * last_lp
                if actual_lag > 0 and actual_lag <= U:
                    ht = partial_ht + abs(c_val) * last_lp
                    if ht <= H_max:
                        avec = partial_a + [c_val]
                        sign = 1 if sum(avec) % 2 == 0 else -1
                        # Dominant pair = two largest |a_i|*log(p_i)
                        contribs = [abs(avec[i]) * lp[i] for i in range(S_size)]
                        sorted_c = sorted(range(S_size), key=lambda i: -contribs[i])
                        dom_pair = tuple(sorted([primes_S[sorted_c[0]],
                                                 primes_S[sorted_c[1]]]))
                        commas.append((ht, sign, tuple(avec), dom_pair))
                return
            for a in range(-R, R+1):
                new_ht = partial_ht + abs(a) * lp[depth]
                if new_ht <= H_max:
                    enumerate_commas(depth + 1, partial_a + [a],
                                    partial_lag + a * lp[depth], new_ht)

        enumerate_commas(0, [], 0.0, 0.0)
        commas.sort()

        # Find jumps
        D = 0
        maxD = 0
        jumps = []
        for ht, sign, avec, dp in commas:
            D += sign
            if abs(D) > maxD:
                maxD = abs(D)
                jumps.append((ht, D, dp, avec))

        n_pairs = binomial(S_size, 2)
        print(f"\n  |S|={S_size}: {len(commas)} commas, max|D|={maxD}, "
              f"n_prime_pairs={n_pairs}")

        # Jump rotation sequence
        print(f"  Jump rotation (dominant pair at each jump):")
        pair_sequence = []
        for ht, d_val, dp, avec in jumps[:15]:
            pair_sequence.append(dp)
            print(f"    h={ht:>8.2f} D={d_val:>+4} pair={dp} vec={avec}")

        # Count pair appearances in jumps
        pair_counts = defaultdict(int)
        for _, _, dp, _ in jumps:
            pair_counts[dp] += 1
        print(f"  Pair appearances in jumps: {dict(pair_counts)}")

        # Per-pair signed sums
        pair_sums = defaultdict(lambda: {'count': 0, 'signed': 0})
        for ht, sign, avec, dp in commas:
            pair_sums[dp]['count'] += 1
            pair_sums[dp]['signed'] += sign
        print(f"  Per-pair balance:")
        for dp in sorted(pair_sums.keys()):
            d = pair_sums[dp]
            r = float(abs(d['signed'])/d['count']) if d['count'] else 0
            print(f"    {dp}: count={d['count']:>5} signed={d['signed']:>+5} "
                  f"|signed|/count={r:.4f}")

    # === C. CF CONVERGENT SCALES vs JUMP HEIGHTS ===
    print("\n=== C. CF CONVERGENT SCALES ===")
    for p1, p2 in [(2,3), (2,5), (2,7), (3,5), (3,7), (5,7)]:
        cf = continued_fraction(log(p1)/log(p2))
        scales = []
        for i in range(8):
            try:
                q = int(cf.convergent(i).denominator())
                if q > 0:
                    h_scale = q * LOG[p2]
                    scales.append((q, h_scale))
            except: break
        print(f"  ({p1},{p2}): scales={[(q, round(h,2)) for q, h in scales[:5]]}")

    # === D. PHI-CLOSURE VALUES AS COMMA COORDINATES ===
    print("\n=== D. PHI-CLOSURE VALUES IN COMMA VECTORS ===")
    closure_vals = {5: -1, 11: 0, 47: 7, 109: 2, 167: -1, 271: 12,
                    283: 24, 293: -10, 487: -15, 733: 18, 911: 43, 1021: 25}
    closure_ints = set(abs(v) for v in closure_vals.values())
    print(f"  Closure value magnitudes: {sorted(closure_ints)}")

    # Check |S|=3 jump vectors
    print(f"  |S|=3 jump vector coordinates that are closure values:")
    primes_S3 = first_primes[:3]
    lp3 = [LOG[p] for p in primes_S3]
    commas3 = []
    for a in range(-50, 51):
        for b in range(-30, 31):
            lag_ab = a * lp3[0] + b * lp3[1]
            c_val = int(math.floor(-lag_ab / lp3[2] + U / lp3[2]))
            actual_lag = lag_ab + c_val * lp3[2]
            if actual_lag > 0 and actual_lag <= U:
                ht = abs(a)*lp3[0] + abs(b)*lp3[1] + abs(c_val)*lp3[2]
                if ht <= 40:
                    sign = 1 if (a + b + c_val) % 2 == 0 else -1
                    commas3.append((ht, sign, a, b, c_val))

    commas3.sort()
    D = 0; maxD = 0; jump_vecs = []
    for ht, sign, a, b, c in commas3:
        D += sign
        if abs(D) > maxD:
            maxD = abs(D)
            jump_vecs.append((a, b, c))

    for avec in jump_vecs:
        matches = [x for x in avec if abs(x) in closure_ints and abs(x) > 1]
        if matches:
            print(f"    vec={avec}: closure matches {matches}")

    # === E. GOLDEN FACTOR AT CASCADE vs PARTICLE vs CLOSURE PRIMES ===
    print("\n=== E. GOLDEN FACTOR PRESENCE ===")

    R_poly = ZZ['x']
    x = R_poly.gen()
    golden = x^2 + x - 1

    test_primes = [23, 47, 67, 107, 109, 137, 167, 191, 197, 199, 251,
                   263, 271, 283, 293, 349, 383, 431, 461, 487, 499, 677]

    cascade_set = {23, 67, 107, 167}
    golden_phi = {23, 67, 107, 167, 191, 199, 251, 383, 461, 499, 677}
    closure_primes = {5, 11, 47, 109, 167, 271, 283, 293, 487, 733, 911, 1021}
    particle_set = {197, 263, 349}

    print(f"  {'p':>5} {'dim':>4} {'gold?':>6} {'type':>15} {'charpoly rem':>20}")
    for p in test_primes:
        try:
            B = BrandtModule(p)
            d = B.dimension()
            T2 = B.hecke_matrix(2)
            cp = T2.charpoly()
            _, rem = cp.quo_rem(golden)
            has_gold = (rem == 0)

            if p in cascade_set:
                typ = 'CASCADE'
            elif p in particle_set:
                pname = {197:'ELECTRON', 263:'MUON', 349:'TAU'}[p]
                typ = pname
            elif p in golden_phi:
                typ = 'tunnel'
            elif p in closure_primes:
                cv = closure_vals.get(p, '?')
                typ = f'closure({cv})'
            else:
                typ = ''

            rem_str = '0' if rem == 0 else str(rem)[:20]
            print(f"  {p:>5} {d:>4} {'YES' if has_gold else 'no':>6} "
                  f"{typ:>15} {rem_str:>20}")
        except: pass

    # === F. PENTAGONAL OVERFLOW AT |S|=7 ===
    print("\n=== F. PENTAGONAL OVERFLOW ===")
    for k in range(3, 10):
        pp = binomial(k, 2)
        cp = 2^(k-1)
        overflow = pp - 15  # excess over vacuum dim
        print(f"  |S|={k}: pairs={pp:>4} cosets={cp:>5} "
              f"overflow_vs_15={overflow:>+4} "
              f"{'<= vacuum' if pp <= 15 else 'OVERFLOW'}")

    # === G. THE BIG PICTURE TABLE ===
    print("\n=== G. THE BIG PICTURE ===")
    print(f"  {'|S|':>4} {'primes':>20} {'pairs':>6} {'cascade p':>10} "
          f"{'dim':>5} {'match':>6}")
    for k in range(3, 8):
        primes_k = first_primes[:k]
        pp = binomial(k, 2)
        # Find cascade prime with dim = pp (if exists)
        cascade_match = None
        for cp, cd in cascade:
            if cd == pp:
                cascade_match = cp
        match_str = f'p={cascade_match}' if cascade_match else '—'
        dim_str = str(pp) if cascade_match else '—'
        print(f"  {k:>4} {str(primes_k):>20} {pp:>6} {match_str:>10} "
              f"{dim_str:>5} {'EXACT' if cascade_match else ''}")

    # Save
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, '166_comprehensive.json'), 'w') as fp:
        json.dump({'status': 'complete'}, fp)
    print(f"\nSaved to _out/166_comprehensive.json")
    print("DONE")
