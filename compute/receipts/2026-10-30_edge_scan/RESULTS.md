# edge_scan — RESULTS

VERDICT: POS — ζ's prime data sit at the edge of positivity at every level tested, and from `x ≈ 4.5` on the positivity
set in the prime weight `λ` collapses to `λ = 1` itself (to the float floor). Positivity interval around `λ = 1`:
`(0.998516, 1 + 9.6e−7)` at `x = 2.99` (one prime power); `(1 − 2.0e−9, 1 + 4.1e−10)` at 4.48; then width
`3.3e−10, 1.7e−10, 1.3e−10, 1.0e−10, 0.9e−10` at `x = 7.4, 12.2, 20.1, 33.1, 54.6` (5 to 16 prime powers). `λ_min(1)` is at
the floor (`|λ_min(1)| ≤ 9e−12`) at every level.

## Reading (what this is, and what it is not)
* It is the explicit formula, seen in the eigenvalues. At `λ = 1` the form is `Σ_ρ ĝ(γ_ρ)·conj ĝ(γ_{1−ρ̄})` (≥ 0 iff the
  resolved zeros are on the line). Once the window space is large, it contains many windows whose transforms nearly vanish
  at every zero that matters (a near-null subspace, eigenvalues `≈ 1e−14`); the prime part `B` is indefinite on that
  subspace, so any `λ ≠ 1` goes negative on one of its directions. At `x = 2.99` the space is small (one near-null
  direction), hence the one-sided, wider interval of prime_weight.
* So "ζ sits at the edge" is not an extra mechanism: positivity of the window form is a measure-zero condition on the
  prime coefficients, met exactly by the arithmetic ones, and RH is the statement that they meet it at every level. The
  open statement is unchanged in strength; this pins its shape (a near-null subspace, the zeros' fingerprint, on which the
  arithmetic weights must be exactly right).
