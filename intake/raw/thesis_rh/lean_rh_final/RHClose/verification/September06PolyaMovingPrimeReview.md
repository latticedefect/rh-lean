# Review of `PolyaMovingPrime` and the normalized finite rate

Status at review time: `RHClose/PolyaMovingPrime.lean` is a draft awaiting its
selected-file check and guarded MCP audit.  This review did not run Lean and
does not claim acceptance.

## Mathematical audit

The normalization in `movingPrimeSum` is correct.  At a positive integer `n`,

`movingWeight w F n = exp (-log n / 2) F(w-log n) = F(w-log n)/sqrt n`,

so multiplying the finite Abel sum by `exp (-w/2)` gives exactly the intended
one-sided moving von Mangoldt sum.  The interval
`Finset.Ioc floor(exp(w-R)) floor(exp(w+R))` is also the exact integer set in
the real interval `(exp(w-R), exp(w+R)]` used by the Abel theorem.  Both
endpoint values are supplied with the correct orientation: the lower
exponential endpoint evaluates `F R`, and the upper endpoint evaluates
`F (-R)`.

The discrepancy algebra has the right scale.  The Abel estimate contributes
`C/log(exp(w-R))^2`; the two moving-integral identities remove the common
`exp(-w/2)` and leave `C/(w-R)^2 * compactDerivativeMoment`.  The chosen
threshold `W=R+log A` ensures the lower endpoint is at least the PNT threshold.
No positivity, RH statement, divergent `tsum`, or infinite prime interchange
is hidden in these finite statements.

The final convergence proof is valid in scope: it is for one fixed compact
profile `F` and a moving finite interval.  It does not yet permit the profile
cutoff index to vary with `w`; the later epsilon argument must choose a fixed
cutoff first and only then send `w` to infinity.

## Likely elaboration pressure points

No semantic defect is visible, but the following proof lines are API-sensitive
and are the likely repair sites if the selected check fails:

1. In `movingWeight_derivative_integral_eq`, bare `field_simp` must prove
   `x * |-(exp(...)/x) * A| = exp(...) * |A|` using `0<x`.  An explicit
   `field_simp [hx0.ne']` followed by `ring` is more robust if it leaves a
   denominator side goal.
2. In the discrepancy rearrangement, `congr 1; ring` relies on the set integral
   and finite sum being syntactically aligned after unfolding.  A named equality
   for `exp(-w/2) * (sum-integral)` would localize any elaboration mismatch.
3. The final `simpa using hdiff.add_const ...` may need a function extensional
   conversion because the source function is `(movingPrimeSum ... w - M)+M`.
   This is routine algebra, not a mathematical gap.

## Exact downstream interface

The next finite object should use the same moving `Finset.Ioc` and the actual
coefficient `Lambda(n)/sqrt(n)`:

```lean
noncomputable def movingPrimeRate (R : Real) (F : Real -> Real) (w : Real) : Real :=
  sum n in Finset.Ioc floor(exp(w-R)) floor(exp(w+R)),
    (Lambda n / sqrt n) * (F (w-log n) + F (w+log n)) /
      (4 * cosh (w/2))
```

For `R<w`, `support F subset Icc (-R) R`, and `1<=n`, the forward translate
vanishes: `F(w+log n)=0`.  Every member of the moving `Ioc` has `1<=n`, since
its lower floor is a natural number and membership is strict at the lower end.
Consequently the exact bridge should be

```lean
movingPrimeRate R F w =
  movingPrimeSum R F w / (2 * (1 + exp (-w))).
```

Here `4*cosh(w/2) = 2*exp(w/2)*(1+exp(-w))`.  Combining this equality with
`movingPrimeSum_tendsto` gives

```lean
Tendsto (movingPrimeRate R F) atTop
  (nhds (compactPoleMoment R F / 2)).
```

For the explicit Pólya cutoffs, a separate adapter should prove, at the exact
taper radius `R_n = n + taperDelta` (the taper parameter is
`2*n+2*taperDelta`, whose support radius is half that), support in
`[-R_n,R_n]`, both endpoint
values zero, and
`compactPoleMoment R_n (cutoffPhi n) = poleMoment (cutoffPhi n)`. Then
`poleMoment_cutoffPhi_tendsto` permits: for every positive epsilon, choose one
fixed cutoff index `N` whose half pole moment is within epsilon of `1/8`, and
only afterward take `w` sufficiently large in the fixed-profile rate theorem.
This proves a finite, moving-prime-rate epsilon approximation.  It does not
control destination values in the jump energy and therefore does not by itself
prove the weighted spectral gap.
