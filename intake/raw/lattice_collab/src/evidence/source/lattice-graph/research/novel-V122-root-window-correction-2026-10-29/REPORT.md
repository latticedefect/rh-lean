# V122: a complete bounded correction from unequal desert cuts

For a specified asymmetric cutoff, Lean now proves a uniform bound on the
**entire** correction to the original Mangoldt gate. All prime powers,
composite frequencies, the original taper and every real height are retained.
The signed upper bound on the compared readout remains open.

## The actual object and completed bound

Use the original root color and outside-desert exponent conditions on
positive pairs a*b=k^d, with cuts a<=2 and b<=B. Average the two cut
orientations to obtain real coefficients. For d>0, 2 in D and B>=k^d,
the exact coefficient is

    a(k) = 1 + c_d * 1_(2 divides k),    c_d = Re(rootOf d).

The finite logarithmic projection is defined by its divisor-convolution
equation, not by an assumed analytic quotient:

    sum_{uv=n} a(u)b(v) = a(n) log n.

For every real X>=2 and natural B>=floor(X)^d, this actual finite equation
has a solution and uniquely determines b(n) for every n<=floor(X). Lean
identifies it with the original von Mangoldt function plus an exact error:

    b(n) = Lambda(n) + delta_d(n),
    delta_d(2^j) = (-1)^(j-1) c_d^j log 2  (j>=1),
    delta_d(n) = 0 otherwise.

Let P(X,t) be this projection's original tapered cosine readout and G(X,t)
be the existing `DesertOctavian.originalMangoldtGate`. The final theorem is

    |P(X,t) - G(X,t)| <= log 2 / (sqrt 2 - 1)

for **every real t**, every real X>=2, every positive degree d, every finite
D containing 2, and every natural B satisfying the stated cutoff. This
includes degrees 2,4,8,16,24. The constant is independent of those choices.
The projection premise in the final bound is its defining equation;
existence and uniqueness are proved separately, with no missing analytic
input. Frequencies above floor(X) never enter the finite-prefix proof.

The estimate follows from a proved exact support reduction and a finite
geometric bound, not sampled heights, statistical cancellation or an
infinite-series convergence assumption. Raw short cut 2 means a<=2; it
does not mean a physical radius whose raw cut would be 2^d.

## Equal-cut obstruction

The other result settles the depth-only prime-sign proposal. For prime p
in D, d>1 and N<p^d, the existing equal-cut coefficient has real part <=0.
The proof identifies its actual integer exponent window and telescopes the
root-of-unity sum exactly, including empty windows. Thus at N=M^d every
prime p>M has nonpositive coefficient at every degree. Nonnegative real
mixtures preserve this obstruction; arbitrary signed or complex mixtures
are not covered.

Increasing depth alone therefore cannot make those equal-cut prime
coefficients positive. This does not rule out depth-dependent bounds on a
whole oscillatory sum. Earlier sign-family and height identities remain
unchanged inputs.

## Lean endpoints

| Result | Source and endpoint |
| --- | --- |
| Actual equal-cut window and all-degree sign | `PrimeWindow.lean`: `rootCutCoefficient_prime_window`; `PrimeWindowSign.lean`: `rootCutCoefficient_prime_nonpos`, `positive_prime_coefficient_requires_full_cut` |
| Actual unequal cuts, symmetrization and restored height | `discovery/AsymmetricCut.lean`: `symmetricRectangularCoefficient_two`, `rectangularCutCoefficient_clock` |
| Exact logarithmic equation, dyadic support and complete reindexing | `LogarithmicProjection.lean`: `dyadicCoefficientAF_logarithmic_equation`; `DyadicProjection.lean`: `dyadicError_support`, `dyadicError_sum` |
| Actual finite projection exists and is unique | `RectangularReadout.lean`: `rectangularLogProjection_two_exists`, `rectangularLogProjection_two_unique` |
| Complete original-weight error bound | `RectangularReadout.lean`: `rectangular_projection_error_bound` |

## Verification and scope

The fresh default-limit build covers nine modules and 67 named transitive
axiom audits. Independent reviews cover all modules and the intended-object
chain. Only `propext`, `Classical.choice` and `Quot.sound` occur; no admissions,
custom axioms or native-decision shortcuts are used. Prior sources remain
unchanged. `VALIDATION.json` captures the build, reviews, source hashes and
reused original-gate dependencies. Run `python3 verify.py --check-only`.

The bounded experiment uses exact cyclotomic coefficients; its decimal
absolute-size diagnostics remain numerical discovery. Neither is used to
prove the uniform error bound. Details are in `discovery/REPORT.md`.

This release does not prove an analytic logarithmic quotient bound or a
full unequal-cut shifted-family expansion. Its object is the actual
rectangular pair-coefficient projection with the proved restored clock.
Nor does a bounded difference from G independently bound P. The new result
controls the correction for this model; it does not close the signed gate,
uniform octavian transfer, or exact growing-height implication to RH.

## Exact next action

Seek an additional arithmetic constraint that independently bounds the
remaining rectangular readout, or a richer cut coupling with both an
independently bounded readout and controlled complete correction. Reuse the
finite-prefix and correction theorems; do not rederive a finite-prime
perturbation or rename G+O(1) as a signed estimate. Any use of unequal
shifted families must first prove their exact identification with the
rectangular object. Keep all original weights and required height quantifiers.
