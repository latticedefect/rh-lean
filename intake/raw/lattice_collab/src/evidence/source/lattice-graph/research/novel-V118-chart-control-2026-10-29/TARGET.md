# V118: chart coefficient control and signed discovery

Continue from the immutable V117 checkpoint and the recovery state in
`../rh-coordination/`. The original corpus and all validated snapshots remain
unchanged. This run has two separate tracks, neither assumed to prove RH.

## Formalization

Prove an absolute c>0 such that each actual noncolliding complete-shell pair
at n>=1 has a degree<=30 stereographic numerator coefficient of magnitude
at least c*n^(-8), on both signed hemisphere charts. Use V117's actual metric
coefficient separation, exact numerator identities and chart coverage. Do not
assume coefficient control or replace the actual profile by an abstract model.

Root investigates an upper comparison of the existing probability-sphere
measure with ordinary chart volume. An exact Jacobian formula is sufficient
but not essential: a proved bounded Lipschitz cone image comparison would also
serve the existing `Measure.toSphere` definition. This is a proposed route,
not a completed theorem or an assumed premise.

The complete subsequent target remains the actual uniform sphere sublevel
estimate C*(n^8*epsilon)^(1/3840). V116's box theorem is already proved.
Logarithmic differential, cutoff/IBP, pair decay and weighted uniform transfer
are subsequent obligations. Standard Mathlib infrastructure may be used to
formalize this project argument; default Lean limits, no admissions/custom
axioms/native shortcuts, and independent source/axiom review apply.

## Discovery

Investigate the actual signed same-height return with its original Mangoldt
weights, every prime power and the complete-shell subdimension structure.
Search the saved work first. Produce a concrete, decisively tested mechanism,
or a precise obstruction that changes the next choice of mechanism. Positive
energy or an identity retaining the unestimated G or G^2 is not a bound.
Calculations guide discovery; any completed theorem must be proved in Lean
over its intended objects. Do not announce novelty from a duplicate identity.

The target signed bound and its exact implication to actual RH remain separate
open obligations even after uniform transfer. No classical-RH web survey.

## Ownership

- `/root/desert_dimensions`: coordination only; four persistent state files.
- `/root/desert_norm_transfer`: `ChartCoefficientControl.lean` and new support
  modules, coefficient endpoint and proof-scope note.
- Discovery worker: `discovery/` exclusively; report exact intended objects,
  duplicates checked, successful/failed tests and remaining premises.
- Root: integration, actual sphere-measure comparison files, build and review.
