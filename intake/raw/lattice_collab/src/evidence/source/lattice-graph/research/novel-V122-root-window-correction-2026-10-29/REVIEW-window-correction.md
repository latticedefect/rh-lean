# Independent review: windows and dyadic correction

Root independently reviewed the formalizer's frozen sources:

| Source | SHA256 |
| --- | --- |
| GeometricWindow.lean | `656bc1d0cce06aa694ab35a81ef495f54f6544d37f909a7c57b43b47e1d88c5c` |
| DyadicCorrection.lean | `85e81e09992a7c3ed72c9ea9163d18a863e9246e7bc2f66530f62a78b753cc9f` |
| LogarithmicProjection.lean | `0a194ec32eafc927ddf036e75ff935f99564c9dba3e3dfc997a86c04f28768b1` |
| ProjectionUniqueness.lean | `3b404ab10cea9a90ee925d456eb67a423c10b12fec7c623b3840d3090047cea0` |

Semantic review passes. The fresh release build and named axiom log supply
the separate compilation evidence. The review covers these sources rather
than inferring their scope from theorem names or experiment results.

The geometric-window proof evaluates the real part of the actual root
powers and telescopes a finite cosine sum at integer endpoints. For the
nonempty symmetric window L+U=d, 1<=L<=U, both sine factors used in the sign
argument lie strictly between angles zero and pi. The sign is strict for a
nonempty window; the separate empty-window case is zero. No continuous
approximation to the allowed integer exponents is used.

The dyadic estimate retains all exponents 1..J. Absolute-value bounds use
only |q|<=1, the exact positive ratio 1/sqrt(2)<1 and bounded multipliers.
Its actual consumer proves the original logarithmic taper lies in [0,1]
when 2^J<=X and X>=2, and retains cos(t log(2^j)) for arbitrary real t.
The geometric bound is finite; no convergence, height average, sampled
inequality or denominator nonvanishing premise is used. The actual root
color's absolute real-part bound is discharged from its proved unit norm.

`logWeight_mul` proves the derivation identity for exact Dirichlet
convolution on positive factor pairs. Natural zero is handled by the
arithmetic-function convention, and every logarithm product rewrite checks
the nonzero factors. Mathlib's already proved von Mangoldt convolution
identity supplies the original arithmetic weights, not a new assumption.
The coefficient function zeta*(1+c*delta_2) has the stated values at every
positive integer and is normalized at one. Its logarithmic equation is
purely algebraic; an analytic quotient is not asserted.

Finite-prefix uniqueness isolates (1,n) in the divisor antidiagonal. Its
coefficient is exactly one; every other positive pair has second factor
strictly below n. Strong induction therefore determines the projection
through the same finite cutoff and uses no coefficient beyond that cutoff.
This justifies the later actual-table identification without postulating
an inverse or an analytic zero-free region.

The complete correction bound needs the separate actual rectangular-table
identification and finite-prefix consumer in RectangularReadout. Those are
independently reviewed in `discovery/REVIEW-projection.md`. None of these
results estimates the remaining original Mangoldt gate or proves RH.
