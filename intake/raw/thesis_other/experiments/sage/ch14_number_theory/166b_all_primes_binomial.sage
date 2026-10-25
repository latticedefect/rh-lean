#!/usr/bin/env sage
"""
Receipt 166b: Check EVERY prime 11-500 for the binomial identity
dim B_2(p) = C(k+1,2) for some k. No selection. All primes.

Also check: golden factor, mod 12, and whether it's a cascade/closure/particle prime.
"""

import json, os

if __name__ == '__main__':

    print("=" * 72)
    print("RECEIPT 166b — ALL PRIMES, BINOMIAL CHECK")
    print("=" * 72)

    R_poly = ZZ['x']
    x = R_poly.gen()
    golden = x^2 + x - 1

    # Pre-compute triangular numbers
    triangulars = {int(k*(k+1)//2): k for k in range(2, 50)}

    golden_phi_set = set()
    closure_set = {5, 11, 47, 109, 167, 271, 283, 293, 487}
    particle_set = {197, 263, 349}

    print(f"\n{'p':>5} {'dim':>4} {'tri?':>6} {'gold':>5} {'mod12':>6} {'type':>12}")
    print("-" * 50)

    for p in prime_range(11, 500):
        try:
            B = BrandtModule(p)
            d = int(B.dimension())
            T2 = B.hecke_matrix(2)

            cp = T2.charpoly()
            _, rem = cp.quo_rem(golden)
            has_gold = (rem == 0)

            mod12 = int(p % 12)

            tri_k = triangulars.get(d, None)
            tri_str = f'T_{tri_k}' if tri_k else ''

            if has_gold:
                golden_phi_set.add(int(p))

            if int(p) in particle_set:
                typ = {197:'ELEC', 263:'MUON', 349:'TAU'}[int(p)]
            elif int(p) in closure_set:
                typ = 'closure'
            elif has_gold and tri_k:
                typ = 'CASCADE'
            elif has_gold:
                typ = 'golden'
            else:
                typ = ''

            gold_str = 'G' if has_gold else ''

            print(f"{p:>5} {d:>4} {tri_str:>6} {gold_str:>5} {mod12:>6} {typ:>12}")
        except:
            pass

    print("\n=== TRIANGULAR DIMENSIONS FOUND ===")
    print("Which primes have dim = T_k for some k?")
    print(f"{'T_k':>5} {'= dim':>6} {'primes with this dim':>30}")
    for k in range(2, 15):
        tk = k * (k + 1) // 2
        matching = []
        for p in prime_range(11, 500):
            try:
                d = int(BrandtModule(p).dimension())
                if d == tk:
                    matching.append(int(p))
            except: pass
        if matching:
            gold_flags = []
            for p in matching:
                if p in golden_phi_set:
                    gold_flags.append(f'{p}*')
                else:
                    gold_flags.append(str(p))
            print(f"  T_{k:>2} = {tk:>4}:  {', '.join(gold_flags)}")

    print("\nDONE")
