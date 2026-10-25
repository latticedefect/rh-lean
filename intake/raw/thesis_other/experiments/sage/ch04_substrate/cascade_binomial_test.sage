#!/usr/bin/env sage
"""
Test: is the cascade dimension EXACTLY the binomial coefficient C(k+1,2)
= the number of prime pairs at |S|=k+1?

Cascade: {23, 67, 107, 167} with dims {3, 6, 10, 15}
C(k+1,2) for k=2,3,4,5: {3, 6, 10, 15}

If yes: what are the first k+1 primes at each rung?
And does |S|=k+1 with those primes give the right comma structure?
"""

if __name__ == '__main__':

    print("=== CASCADE DIMS vs BINOMIAL COEFFICIENTS ===\n")

    cascade = [(23, 3), (67, 6), (107, 10), (167, 15)]
    first_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

    for p, dim in cascade:
        # Find k such that C(k+1, 2) = dim
        for k in range(2, 20):
            if binomial(k+1, 2) == dim:
                S_primes = first_primes[:k+1]
                n_pairs = binomial(k+1, 2)
                print(f"  p={p:>4} dim={dim:>3} = C({k+1},2) = {n_pairs}")
                print(f"    |S|={k+1}, primes = {S_primes}")
                print(f"    {n_pairs} pairs: ", end="")
                pairs = [(S_primes[i], S_primes[j])
                         for i in range(len(S_primes))
                         for j in range(i+1, len(S_primes))]
                print(pairs)
                print()
                break

    # The pentagonal transition
    print("=== PENTAGONAL TRANSITION ===\n")
    print(f"  |S|=7 (primes {{2..17}}): C(7,2) = {binomial(7,2)} pairs")
    print(f"  dim B_2(167) = 15 = C(6,2)")
    print(f"  21 > 15: the pair count OVERFLOWS the CP³ mode count")
    print(f"  The 6 extra pairs = 21 - 15 = {21-15} = Z_B")
    print()

    # Check: does the 149b n_pairs column match?
    print("=== CHECK vs 149b DATA ===\n")
    print("  149b used complementary COSET pairs (2^{k-1}), not prime pairs C(k,2)")
    print("  Coset pairs: |S|=2 -> 2, |S|=3 -> 4, |S|=4 -> 8, |S|=5 -> 16")
    print("  Prime pairs: |S|=2 -> 1, |S|=3 -> 3, |S|=4 -> 6, |S|=5 -> 10")
    print("  These are DIFFERENT objects!")
    print()
    print("  The cascade dims match PRIME pairs C(k+1,2), not coset pairs 2^{k-1}")
    print("  But 150e's n_pairs column used the coset count, not the prime count")
    print()

    # The connection
    print("=== THE CONNECTION ===\n")
    for k in range(2, 8):
        prime_pairs = binomial(k+1, 2)
        coset_pairs = 2^(k-1)
        ratio = float(coset_pairs / prime_pairs) if prime_pairs > 0 else 0
        print(f"  |S|={k+1}: prime pairs C({k+1},2)={prime_pairs:>3}, "
              f"coset pairs 2^{k}={coset_pairs:>4}, ratio={ratio:.2f}")

    print("\nDONE")
