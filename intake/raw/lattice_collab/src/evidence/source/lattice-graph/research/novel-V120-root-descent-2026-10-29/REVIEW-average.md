# Independent review: actual outside-prime averaging

Reviewer: root; author: `/root/desert_norm_transfer`.
Reviewed `ActualPartialAverage.lean`, SHA256
`88298380f24d23d4cf770ea7acce5356d1c41e1f49020818f983eda5d2125a64`.

The averaged finite prime set is exactly `primesBelow(N+1) \ D`. The
coverage lemma proves that, inside the positive integer cutoff, its valuation
divisibility condition is equivalent to the full condition outside D. A prime
with a nonzero valuation divides the positive integer and therefore lies
below N+1; nonprimes and primes above the cutoff have zero valuation. This
justifies the apparent passage from a finite set to all natural indices.

The weighted identity uses the existing exact root-character filter. Its
normalization is d raised to the cardinality of the outside set; the two
character factors and arbitrary coefficient b(n) stay inside the original
finite sum. It introduces no averaging over height and no bound on b. The
cpow specialization is definitionally the previously proved partial family.

The absence of a primality assumption on D is sound for this theorem: its
only job is to identify the average with the filtered sum. The separate
integer-kernel decomposition still explicitly requires D to consist of
primes. The empty set, empty integer range and d=1 cases are included.

This closes the finite outside-average identification left open by the two
algebra files reviewed in `REVIEW-root-algebra.md`. It does not prove that the
partial family, or its bilinear average, bounds the original gate.

No semantic defect found. The central fresh build and named axiom audit are
the compilation evidence for release.
