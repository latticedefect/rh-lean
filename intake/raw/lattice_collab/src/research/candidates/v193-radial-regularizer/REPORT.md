# V193 uniform derivative bound for the actual radial regularizer

Status: `lean_candidate`, awaiting independent intended-object review.
One new mathematical module, `RadialRegularizer.lean`, imports unchanged
`PhaseCutoff`, accepted V192 `ScalarQuotientBounds`, and standard calculus.
V188/V191 are immutable consumer context, with no composite-chain import.

## Exact scope

On actual `DesertOctavian.ClockEuclidean`, independently define the literal map

```
R_epsilon(v) = phaseScalarQuotient(norm(v)^2 / epsilon^2) smul v.
```

Write `g = phaseScalarQuotient` and `u = norm(v)^2/epsilon^2`. The unchanged
quotient uses the original cutoff radii 1 and 4 and totalized division at zero.
`phaseRadialRegularizer_contDiff` proves actual global smoothness for every
real epsilon, including zero. `phaseRadialRegularizer_norm_le` proves
`norm(R_epsilon(v)) <= norm(v)` on the same entire domain.

`phaseRadialRegularizer_fderiv_apply` proves, for every real epsilon and
all vectors v,w, exactly

```
fderiv Real R_epsilon v w =
  g(u) smul w + (2/epsilon^2 * deriv g u * inner Real v w) smul v.
```

The derivative is obtained from the actual squared-norm derivative, scalar
chain rule and scalar multiplication product rule. All differentiability
premises are discharged using unchanged actual global smoothness. The
derivative formula has no nonzero-vector or positive-scale premise.

For positive epsilon, Cauchy–Schwarz bounds the second term by
`2 * abs(u * deriv g u) * norm(w)`. This uses `u >= 0` and exact multiplication
of the two norm(v) factors; it never divides by norm(v). V192 supplies
`abs(g(u)) <= 1`. The operator norm criterion gives the pointwise bound

```
norm(fderiv Real R_epsilon v) <= 1 + 2 * abs(u * deriv g u).
```

Finally `phaseRadialRegularizer_uniform_derivative_bound` proves

```
exists K : Real, 0 < K and
  forall epsilon : Real, 0 < epsilon -> forall v : ClockEuclidean,
    norm(fderiv Real R_epsilon v) <= K.
```

The proof takes `K = 1 + 2*B`, where V192 proves one `B > 0` bounding
`abs(u*deriv g u)` for every real u. K precedes both epsilon and v and
has no dependence on them. The origin, both thresholds u=1,4, the entire
transition and the unbounded tail are included by universal quantification.
No sampled constant, assumed derivative bound, compact-input restriction,
profile nonmatch, or nonzero-vector hypothesis remains.

## Verification

The corrected affected proof and audit passed before this final fresh combined
command, run from the portable repository root:

```sh
python3 research/candidates/v193-radial-regularizer/check.py --docker --upstream .build/source-rebuild-final-2026-10-31 --output .build/v193-author-final
```

In the shared parent workspace, the required driver check precedes mutations
and builds; `evidence/COMMANDS.json` records it. Standalone portable
reproduction does not require a parent workspace or driver script.

The final check passes at default limits with exactly three fresh targets:
unchanged V192 `ScalarQuotientBounds`, new `RadialRegularizer`, and `Audit`.
`evidence/BUILD_RESULT.json` retains source/object/log hashes, toolchain and
dependency identities, all seven immutable source/context pins, and all 251
unchanged upstream source/object/log triples. The eighth INPUTS pin is historical
NEXT_TASK navigation, not a compiler input. It also matches at author freeze.
The offline image is pinned, Lean is 4.28.0, and Mathlib revision is
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

Exhaustive selection by defining module covers all seven owned constants in
every namespace: six public source declarations, zero private declarations,
and the generated `phaseRadialRegularizer.eq_1`. Only `propext`,
`Classical.choice`, and `Quot.sound` occur transitively. Exact names/axioms
are retained in `evidence/DECLARATIONS.json`. The final source/object/log
triples match the successful affected proof/audit and unchanged V192 build.
There are no admissions, custom axioms, native shortcuts, raised limits or
proof warnings. Earlier elaboration diagnostics are retained. `FREEZE.json`
identifies the immutable author artifacts for independent review.

## Remaining obligations

Independent intended-object review and root release integration remain.
Actual varying-shell uniform profile jets are still missing: bounding C and
its first derivative requires second derivatives of the original profiles.
The chain/product bounds, original ordered half-frame coefficients,
frame/divergence transport and V191 same-sphere cost bound remain separate.
Per-triple compactness does not supply varying-triple uniformity. This unit
proves no uniform composite cost, epsilon optimization, original-weight shell
sum, correlation decay, or height transfer. The proved actual-height connection
is retained. Uniform actual H-G transfer, independent signed every-height
control and the exact RH implication remain three distinct open duties.
No successor runs.
