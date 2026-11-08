# V192 uniform bounds for the actual scalar quotient

Status: `lean_candidate`, awaiting independent intended-object review.
One new mathematical module, `ScalarQuotientBounds.lean`, imports unchanged
`PhaseCutoff` and three standard Mathlib calculus/boundedness modules. The
V188/V191 consumer chain is immutable context and is not rebuilt or imported.

## Exact scope

Write `chi = DesertOctavian.phaseScalarCutoff` and
`g = DesertOctavian.phaseScalarQuotient`. These are the original functions
`chi(u) = 1 - phaseUnitBump(u)` and `g(u) = chi(u)/u`, with original radii
1 and 4 and the original totalized division at zero. No cutoff is replaced.

`phaseScalarQuotient_abs_le_one` proves `abs(g(u)) <= 1` for every real `u`.
On `abs(u) <= 1`, the unchanged cutoff vanishes and so does the quotient.
On the complement, the cutoff lies in `[0,1]` and `abs(u) > 1`, giving the
same bound. This covers zero, the thresholds `u = 1,4`, and every point of
the unbounded positive tail, as well as every negative input.

`phaseScalarCutoff_deriv_bounded` proves one `C >= 0` bounds
`abs(deriv chi u)` for every real `u`. The actual bump has compact support;
Mathlib's `HasCompactSupport.deriv` retains compact support of its derivative.
Its actual global smoothness gives continuity of that derivative. The
compact-support boundedness theorem gives a bound on its entire real domain,
including the complement of the support and both boundary points. Finally
`deriv chi u = -deriv phaseUnitBump u`. This is a fixed scalar constant,
independent of every shell, profile, epsilon, or time parameter.

`phaseScalarQuotient_deriv_identity` proves exactly

```
deriv chi u = g u + u * deriv g u
```

for every real `u`, using the unchanged `u*g(u)=chi(u)` theorem. All product-rule
differentiability premises are discharged by the actual global smoothness
of `g`; zero is included without dividing by `u` in the derivative proof.

`phaseScalarQuotient_weighted_deriv_bounded` takes `B=C+1 > 0` and applies
the triangle inequality to `u*deriv g u = deriv chi u - g u`.
`phaseScalarQuotient_uniform_bounds` proves the stronger endpoint

```
exists A > 0, exists B > 0, forall u : Real,
  abs(g u) <= A and abs(u * deriv g u) <= B.
```

Here `A=1`. The requested `phaseScalarQuotient_uniform_bounds_nonneg`
restricts only the universal input to `u>=0`, keeping both constants before
that input. No differentiability, derivative-bound, tail, nonmatch, profile,
or compact-domain premise remains in either uniform endpoint.

## Verification

The affected proof and audit passed before the final fresh combined command:

```sh
python3 research/candidates/v192-scalar-quotient-bounds/check.py --docker --upstream .build/source-rebuild-final-2026-10-31 --output .build/v192-author-final
```

The final check passes at default limits with exactly two fresh targets:
`ScalarQuotientBounds` and `Audit`. `evidence/BUILD_RESULT.json` retains all
source/object/log hashes, compiler and dependency identities, the five enforced
input/context pins, and all 251 unchanged upstream source/object/log triples.
The sixth packet pin is historical navigation, excluded from build enforcement.
The offline image is pinned, Lean is 4.28.0, and Mathlib revision is
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

Exhaustive environment selection by defining module audits all eight constants
owned by this mathematical module in every namespace. They comprise eight
public declarations, zero private constants and zero generated constants.
Only `propext`, `Classical.choice`, `Quot.sound` occur transitively. Exact names
and axiom sets are in `evidence/DECLARATIONS.json`. The final source/object/log
triples match the successful affected build. There are no admissions, custom
axioms, native shortcuts, raised limits or proof warnings. Commands, earlier
elaboration diagnostics, preservation checks and final logs are retained;
`FREEZE.json` identifies the immutable author artifacts.

## Remaining obligations

Independent intended-object review and root release integration remain.
Actual varying-shell uniform profile jets are still missing: bounds on P,Q,C
and first derivatives of C require second derivatives of the original profiles.
The radial derivative estimate, coefficient/frame transport, and the bound on
V191's same-sphere derivative cost remain separate. No uniform cost estimate,
epsilon optimization, shell sum, correlation decay or height transfer follows
from this scalar unit alone. The proved actual-height connection is retained.
Uniform actual H-G transfer, independent signed every-height control and the
exact RH implication remain three distinct open obligations. No successor runs.
