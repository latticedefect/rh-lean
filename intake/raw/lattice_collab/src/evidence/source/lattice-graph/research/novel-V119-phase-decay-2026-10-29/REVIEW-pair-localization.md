# Independent review: actual pair localization and rotation frame

Reviewer: `/root/desert_norm_transfer`, independent of the authorship of
`PairLocalization.lean` and `RotationFrame.lean`. Reviewed the source statements
and proofs at the current locally clean checkpoint. No semantic issue found.
The final fresh build and complete axiom audit remain root-owned. The separate
`PairIntegration.lean` cost identity is not covered by this first review;
its final source will be reviewed after the author freezes it.

## Pair localization

`localizedPairOverlap` integrates the exact smooth product
`chi_epsilon*exp(i*t*psi_kl)` on the existing probability sphere. The phase
orientation is inherited from the proved original `pairOverlap` identity.
`pairOverlap_localization_error` applies to all actual shell pairs, including
collisions, for every epsilon>0 and every real t.

The pointwise error is `(1-chi_epsilon)*exp(i*t*psi)`. The exponential has norm1
and the cutoff is in [0,1], so the error norm is at most1. It vanishes outside
`{||F||≤2*epsilon}` because the constructed cutoff equals1 at or above that
threshold. The proof uses an indicator of precisely this measurable set.
Both integrands are integrable: the first is the literal original pair
integrand, and the second is globally smooth restricted to the compact sphere.
Hence converting the difference of integrals to the integral of the difference
is justified, and the norm is bounded by the probability of this set. There
is no extra factor2 in the pointwise norm bound.

`pairOverlap_localization_error_uniform` then invokes the already verified
actual sphere small-gradient theorem, retaining the threshold inside
`C*(n^8*(2*epsilon))^(1/3840)`. Noncollision is needed here for the small-gradient
theorem; no height restriction, representative selection or positive-only
prime restriction is introduced. C is the existing absolute constant.

## Updated rotation frame

`coordinateTangent i j x = x_i e_j - x_j e_i` is zero on the diagonal and is
the actual rotation generator off the diagonal. Thus the newly added
`continuous_tangentDeriv` and `integral_tangentDeriv_eq_zero` cover all ordered
pairs correctly: diagonal terms vanish, and distinct-coordinate terms invoke
the previously proved rotation theorem with its `i≠j` premise.

The finite reconstruction identity sums over all ordered (i,j), giving

    sum (x_i v_j-x_j v_i) J_ij(x)
      = 2*||x||^2*v - 2*<x,v>*x.

Its unit-sphere tangent specialization is exactly `2v`, consistent with the
factor1/2 in `escapeRotationCoefficient`. The specialization to the actual
cross-gradient uses the already proved Euclidean radial orthogonality. No
unproved spanning or metric-identification premise is inserted.

## Boundary

The localization error is a genuine uniform quantitative estimate. The frame
and integration-by-parts identities are exact. They do not by themselves
bound the resulting coefficient derivatives uniformly by `C*epsilon^(-2)`
or prove a quantitative decay rate for pairOverlap. The actual derivative
cost, its uniform size, and the eventual signed arithmetic bound remain
separate statements.
