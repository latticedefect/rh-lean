"""
106_mass_gap_sieve.sage
THE MASS GAP AS A SIEVE.

The mass gap at each q is (sqrt(q)-1)^2 > 0 for q >= 2.
At q -> 1: the gap closes to 0. The sieve opens.

Test: does the sieve structure at the four Hecke frequencies
q = 2, 3, 5, 7 determine the prime distribution?

At each level p, the Brandt module B_q(p) has:
- Eisenstein eigenvalue q+1 (the photon)
- Cuspidal eigenvalues in [-2*sqrt(q), 2*sqrt(q)] (Deligne)
- Gap = (q+1) - 2*sqrt(q) = (sqrt(q)-1)^2

The photon ALWAYS passes through (q+1 > 2*sqrt(q) for q >= 2).
The cuspidal modes are SIEVED: they live in the band, not above it.

Question: is the number of cuspidal modes that are "close to"
the Eisenstein value (within some fraction of the gap) related
to the primality of p?

More precisely: at a prime p, the spectrum of B_2(p) has certain
properties. At a COMPOSITE n, B_2(n) doesn't even exist (Brandt
modules are defined only at primes). The Brandt module IS the
primality sieve — it exists only at primes.

The deeper question: as p -> infinity, the cuspidal spectrum
fills the KM band [-2sqrt(q), 2sqrt(q)]. The GAP between the
photon at q+1 and the band edge at 2sqrt(q) stays FIXED at
(sqrt(q)-1)^2. The gap is the INVARIANT of the sieve — it
doesn't close as p -> infinity (at fixed q >= 2).

At q -> 1: the gap closes. The Brandt module at q=1 would be
the identity matrix (T_1 = I), with ALL eigenvalues = 1 = q+1.
No gap, no sieve. Everything passes through.

The primes get rarer because the DENSITY of Brandt-module-carrying
integers (= primes) among all integers is 1/log(x) by PNT. The
mass gap sieve GENERATES this density: at each q >= 2, the sieve
cuts away the composite structure (which has no Brandt module).
At q -> 1, the sieve opens and EVERY integer would have a "module"
— but there is no gap to protect anything.

TEST: compute the "spectral sieve score" at each prime — how
well the four-q spectrum separates the photon from the band.
Compare with the prime gap distribution.

OUTPUT: data only.
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" THE MASS GAP AS A SIEVE")
print("=" * 72)

hecke_qs = [2, 3, 5, 7]

# §1: The gap at each q
print("\n§1 THE FOUR SIEVES")
print("-" * 60)
print(f"  {'q':>4s} {'q+1':>6s} {'2*sqrt(q)':>10s} {'gap':>8s} {'gap/(q+1)':>10s}")
print("  " + "-" * 42)
for q in hecke_qs:
    qp1 = q + 1
    band = 2*np.sqrt(q)
    gap = (np.sqrt(q) - 1)**2
    print(f"  {q:>4d} {qp1:>6d} {band:>10.4f} {gap:>8.4f} {gap/qp1:>10.4f}")

# §2: At each prime p, compute how close the top cuspidal eigenvalue
# is to the Eisenstein value at each q.
print("\n\n§2 SIEVE SCORE: (q+1 - max|cusp|) / gap AT EACH PRIME")
print("-" * 60)

test_primes = [p for p in primes(11, 500)]

print(f"  {'p':>5s} {'H':>4s}", end="")
for q in hecke_qs:
    print(f" {'score_q='+str(q):>10s}", end="")
print(f" {'product':>10s} {'log(p)':>8s}")
print("  " + "-" * (10 + 10*len(hecke_qs) + 20))

scores_by_p = []

for p in test_primes:
    try:
        BM = BrandtModule(p)
        n = BM.dimension()
        if n < 3:
            continue

        sieve_scores = []
        for q in hecke_qs:
            B_q = BM.hecke_matrix(q)
            B_mat = matrix(ZZ, n, n, lambda i,j: B_q[i,j])
            evs = sorted([float(e) for e in B_mat.change_ring(RDF).eigenvalues()], reverse=True)

            photon = evs[0]  # q+1
            max_cusp = max(abs(e) for e in evs[1:])
            gap = (np.sqrt(q) - 1)**2
            score = (photon - max_cusp) / gap  # how much of the gap is used
            sieve_scores.append(score)

        product = np.prod(sieve_scores)
        log_p = float(log(RDF(p)))

        scores_by_p.append((int(p), n, sieve_scores, product, log_p))

        if p in [23, 67, 107, 167, 197, 263, 349] or len(scores_by_p) % 20 == 0:
            marker = "*" if p in [23, 67, 107, 167, 197, 263, 349] else " "
            line = f"  {int(p):>4d}{marker} {n:>4d}"
            for s in sieve_scores:
                line += f" {s:>10.4f}"
            line += f" {product:>10.4f} {log_p:>8.4f}"
            print(line)
    except:
        pass

# §3: Does the sieve score correlate with the prime gap?
print("\n\n§3 SIEVE SCORE vs PRIME GAP")
print("-" * 60)

# For each pair of consecutive primes, compare the sieve score
# with the gap to the next prime
print(f"  {'p':>5s} {'gap_next':>10s} {'product':>10s} {'product*log(p)':>14s}")
print("  " + "-" * 42)

for i in range(min(len(scores_by_p)-1, 40)):
    p, h, scores, prod, lp = scores_by_p[i]
    p_next = scores_by_p[i+1][0]
    gap_next = p_next - p
    if i < 10 or i % 10 == 0:
        print(f"  {p:>5d} {gap_next:>10d} {prod:>10.4f} {prod*lp:>14.4f}")

# §4: The q -> 1 limit of the sieve
print("\n\n§4 THE q -> 1 LIMIT: THE SIEVE OPENS")
print("-" * 60)

# At q = 1: gap = (1-1)^2 = 0. T_1 = I (identity).
# All eigenvalues = 1 = q+1. No sieve.
# The Brandt module at "q=1" is trivial.

# But the RATIO of consecutive sieve scores as q decreases:
print(f"  Gap ratios for consecutive q:")
for i in range(len(hecke_qs)-1):
    q1, q2 = hecke_qs[i], hecke_qs[i+1]
    g1 = (np.sqrt(q1) - 1)**2
    g2 = (np.sqrt(q2) - 1)**2
    print(f"    gap(q={q2}) / gap(q={q1}) = {g2:.4f} / {g1:.4f} = {g2/g1:.4f}")

# The gap grows as q grows. The STRONGEST sieve is at q = 7 (gravity).
# The WEAKEST sieve is at q = 2 (EM). The q=1 sieve doesn't exist.
# Primes that survive all four sieves have increasingly restricted spectra.

# §5: The key test: does the product of sieve scores times log(p)
# approach a constant?
print("\n\n§5 DOES product * log(p) STABILIZE?")
print("-" * 60)

products = [(p, prod * lp) for p, h, s, prod, lp in scores_by_p]
if len(products) > 10:
    bins = [(0, 20), (20, 40), (40, 60), (60, 80)]
    for lo, hi in bins:
        if hi <= len(products):
            vals = [v for _, v in products[lo:hi]]
            p_range = f"{products[lo][0]}-{products[min(hi-1,len(products)-1)][0]}"
            print(f"  primes {p_range:>10s}: mean product*log(p) = {np.mean(vals):>10.4f} +/- {np.std(vals):>8.4f}")
