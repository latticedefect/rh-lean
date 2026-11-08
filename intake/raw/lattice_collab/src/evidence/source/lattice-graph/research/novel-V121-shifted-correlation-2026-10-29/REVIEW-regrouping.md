# Independent review: actual pair regrouping and full shifted correlation

Reviewed by the ShiftedCharacters/ShiftedCorrelation worker on 2026-10-29. This review covers the root-authored frozen sources below, not the reviewer's own two proof modules.

| File | SHA256 |
| --- | --- |
| PairRegrouping.lean | `7d23ef88f0f0be1780483fe8af6c48884f2a62eac30092dd30868958819bd8b6` |
| FullCorrelation.lean | `376e83337cc2ccd67348f8558c966f134292c31642dbc966a77404534374d5c9` |

**Result: semantic review passes.** Root reported clean local compilation with exit 0 and an empty log. This review does not substitute for the central fresh build, named transitive axiom audit, and immutable-source manifest prepared by root.

## Actual arithmetic fibers

`rootCutPairs_eq_product_fiber` identifies the original V120 pair set exactly with a product fiber of the new admissible-pair set. The forward implication gets all product valuations divisible by `d` from the equality to `k^d`; the reverse implication preserves the two outside-D conditions and both original bounds. There is no missing primality assumption on `D`: factorization at nonprimes is already zero, and these arguments require only the actual valuation conditions.

`admissible_pair_has_root` applies the existing perfect-power characterization to a strictly positive product. Positivity is supplied by each factor's membership in `Icc 1 N`, so factorization's convention at zero cannot create a spurious pair. The returned root is positive because `d>0`; `k <= k^d = a*b <= N*N` puts it in the finite range. The theorem itself states existence; uniqueness is then used explicitly in `sum_admissible_pairs_by_root` through injectivity of the positive-degree natural power map. Hence no pair is dropped or counted twice.

`admissible_pair_clock_sum` uses the existing V120 `rootCutCoefficient_clock` on every exact fiber. It does not define new coefficients to fit the desired answer. The actual first-factor color and two cpow weights become the existing coefficient times `k^(-s)`.

## Cutoff and normalization

`rootCutPairs_eq_empty_of_lt` proves an exact support obstruction: if `N*N < k^d`, both original factor bounds make that fiber empty. For `N=M^d`, strict monotonicity of the natural power map gives a zero tail at `k>M*M`. `root_coefficient_sum_pow_cutoff` removes only those proved-zero terms. It does not claim every coefficient inside `1..M*M` is nonzero. The proofs include `N=0`, `M=0`, `d=1`, and empty `D` without changing the definitions.

`full_shifted_root_correlation` combines the literal shifted-family pair expansion with this regrouping. The correlation is bilinear: neither family factor is conjugated. The shift is the actual coordinatewise increment modulo `d`; the color-on-second to color-on-first swap is an explicit input theorem, not a change of sign convention by assertion.

`shiftedRootCorrelation_eq` divides the finite sum by `d^|D|`, whose nonvanishing follows from `d>0`. `shiftedRootCorrelation_pow_cutoff` then gives the exact normalized identity at `N=M^d`, with the original V120 coefficient and upper index `M*M`.

## Critical-height readout

`critical_cpow_re` works only at positive integer `k`, as required by the finite sum. It uses the real logarithm of the positive base, splits the complex exponent, and uses cosine's evenness to obtain `k^(-1/2) cos(t log k)`. There is no branch ambiguity or change from `t` to `t/d` at this returned frequency.

`shiftedRootCorrelation_real_readout` uses V120's proved zero imaginary part of `rootCutCoefficient`. The resulting finite real sum contains every integer frequency through `M*M`, with its actual coefficient. It retains composite frequencies as well as prime powers; it does not silently project to primes or replace its coefficients by Mangoldt weights.

## Remaining proof boundary

This closes the exact identification of the full shifted root correlation with the existing arithmetic cutoff coefficients, including its literal critical-height readout. It is not an inequality or a cancellation estimate. No positivity, signed desert bound with the original Mangoldt/taper weights, uniform octavian transfer estimate, or RH implication follows merely from this identity. Any proposed estimate must supply an additional independently proved constraint on these actual coefficients or their full weighted sum.
