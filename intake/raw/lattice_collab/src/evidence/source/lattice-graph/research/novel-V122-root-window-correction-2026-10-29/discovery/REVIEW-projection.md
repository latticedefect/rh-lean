# Independent semantic review: exact logarithmic projection

Reviewer: `/root/desert_signed_discovery`; no authorship of reviewed modules.
This is a source-level semantic review. The final release's fresh compilation,
transitive axiom audit and hash manifest supply machine-check evidence.

## Frozen logarithmic coefficient module

`LogarithmicProjection.lean` SHA256:
`0a194ec32eafc927ddf036e75ff935f99564c9dba3e3dfc997a86c04f28768b1`.

Semantic PASS for the stated declarations:

- `logWeight_mul` is the exact derivation law for Dirichlet convolution.
  The divisors-antidiagonal membership supplies nonzero factors before the
  real logarithm product law is used. The zero index is covered by the
  arithmetic-function convention, not by a missing positive-index premise.
- `logWeight_zeta` uses the actual constant-one arithmetic zeta coefficients
  on positive integers. It is not an assertion about the analytic Riemann
  zeta function on the critical line.
- `dyadicCoefficientAF` is exactly zeta convolved with the factor supported
  at1 and2. Its logarithmic equation follows from the derivation law,
  zeta*vonMangoldt=log, and the proved dyadic factor equation.
- `dyadicCoefficientAF_apply` proves the literal value
  1+c*indicator(2 divides n) at every positive integer. Composites and all
  prime powers are retained. Its zero exclusion matches the convention that
  arithmetic functions vanish at zero.
- The resulting coefficient equation has the sign of the **negative**
  logarithmic derivative: weighting a_n by log n corresponds to minus the
  s-derivative. No analytic division, denominator bound or series convergence
  is inferred.

## Dyadic support and complete finite reindexing

Reviewed `DyadicProjection.lean` SHA256:
`7df8c1980557ae9fc43608af4cad5dcbee9c90af8490b8255a5a42a5d38203ff`.
The author confirmed clean local compilation and froze this exact hash.
The combined release build and transitive audit remain separate evidence.

Semantic PASS for the mathematical statements and proofs:

- `twoPulse_mul_apply` is exact convolution by the delta at2. The proof
  explicitly handles index0 and the nondivisible case.
- `dyadicError` starts at2 and recursively halves positive even indices
  greater than2. Its recursion therefore includes every positive power of2
  and terminates at zero correction for any odd factor greater than1.
- `dyadic_error_recurrence` and `dyadicFactor_mul_error` prove the precise
  cancellation needed for the logarithmic factor projection. The sign is
  c*(-c)^(j-1)*log2 at2^j.
- `dyadicError_pow` gives the explicit coefficient at every exponent j>0.
  `dyadicError_support` proves that every nonzero correction has this form;
  the implication does not falsely require nonzero corrections when c=0.
- `dyadicError_sum` is exact at every natural cutoff K and for arbitrary
  real weights f. It reindexes through floor(log_2 K), handles K=0, preserves
  the endpoint2^j=K, and proves injectivity and zero contribution off the
  dyadic image. Consequently inserting the original height/taper weight is
  legitimate once the consumer proves its cutoff relation.

## Actual finite prefix: existence, uniqueness and original-gate bound

`ProjectionUniqueness.lean` SHA256:
`3b404ab10cea9a90ee925d456eb67a423c10b12fec7c623b3840d3090047cea0`.

`RectangularReadout.lean` SHA256:
`2e77404c7b1ae995fd67f7270e2a78a781a5953aa539ec1776caa5137449fba1`.

Root confirmed clean local compilation and froze these reviewed sources.
Semantic PASS for the full finite projection consumer:

- `convolution_prefix_unique` requires only the normalizing value a(1)=1
  and equality of the two convolutions through K. Strong induction removes
  the pair(1,n); every remaining right factor is strictly below n. Index0
  vanishes by the arithmetic-function convention. No analytic invertibility
  or nonvanishing hypothesis is hidden in this result.
- `RectangularLogProjection` is explicitly the finite convolution equation
  of the actual `symmetricRectangularCoefficient` table. It is a definition
  of the coefficient projection, not a premise about analytic logarithms.
- `rectangular_two_prefix` proves the actual table equals the identified
  dyadic arithmetic function through K under d>0,2∈D and K^d≤B. Every divisor
  entering the convolution is positive and at most n≤K, so the same actual
  long-cut condition covers every coefficient used in the equation.
- `rectangularLogProjection_two_exists` supplies the explicit solution
  vonMangoldt+dyadicErrorAF. Thus the projection premise in the final bound
  has a proved witness for every stated D,d,B,K.
- `rectangularLogProjection_two_unique` proves every solution agrees with
  this witness at every index through K. Values beyond K are unrestricted
  and absent from the readout, exactly as required for a finite projection.
- `arithmeticReadout_original` unfolds the imported V115
  `DesertOctavian.originalMangoldtGate` and `DesertTransfer.gateWeight`.
  The checked source definitions use the same Icc2 floor(X), actual
  vonMangoldt values, n^(-1/2), logarithmic taper and cos(t*log n).
  This is an equality to the pre-existing original object, not an analogous
  toy gate or a height-averaged substitute.
- `arithmeticReadout_dyadic_difference` subtracts those complete integer
  sums and only then invokes proved dyadic support/reindexing. The extra
  index1 is zero. Every positive power of2 through floor(X), including an
  endpoint with zero taper, remains in the exact finite correction.
- `rectangular_projection_error_bound` proves, for every real X≥2 and
  every real t, every d>0, every finite D with2∈D, and every natural
  B≥floor(X)^d, that any actual finite projection b satisfies

      |arithmeticReadout b X t - originalMangoldtGate X t|
        ≤ log2/(sqrt2-1).

  Its exponent cutoff is exactly floor(log_2 floor(X)). The proof derives
  2^J≤floor(X)≤X, applies the actual-root coefficient bound, and uses the
  complete finite tapered estimate. The constant is independent of D,d,B,
  X,t and the unknown gate. The quantified projection b is available by
  the existence theorem above, so this is not a bound conditional on an
  unproved substantive analytic assumption.

## Final scope

The finite actual coefficient/projection chain is closed at the stated
rectangular pair object. The full unequal shifted-family expansion remains
a further identity; no such identity is imported implicitly by this review.
No analytic quotient of finite or infinite Dirichlet series is asserted.
The remaining readout is G plus a uniformly bounded correction; it has not
received an independent signed upper estimate. The distinct octavian
transfer and exact growing-height RH implication are also not established
by these statements. No statistical calculation is used as proof here.

The final release's fresh nine-module build and central transitive axiom
audit are root-owned. This independent review verifies mathematical scope
and the exact source hashes above; it does not substitute for that audit.
