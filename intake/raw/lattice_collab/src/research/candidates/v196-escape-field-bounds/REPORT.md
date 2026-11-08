# V196 uniform actual escape-field bounds

Status: `lean_candidate`, author verification PASS; independent intended-object review pending.

`EscapeFieldBounds.lean` states one K>0 before all positive n,m, every actual
b:ShellIndex m, ordered i,j:ShellIndex n, every epsilon>0 and every original
ClockSphere point. It bounds the norm of unchanged V188.compositePhaseEscape
and the operator norm of its first full ambient Frechet derivative by
K/epsilon². The stronger closed-unit-ball endpoint is explicit. There is no
nonmatch, nonzero-profile, nonzero-C, per-triple constant or assumed derivative
bound in either unconditional endpoint.

The exact bridge unfolds V188.compositePhaseEscape, V187.compositeGradientRatio
and V193.phaseRadialRegularizer to identify the original field with

```
E(v) = (8 * P(v) * Q(v) / epsilon²) • R_epsilon(C(v)).
```

A second exact identity separates the scalar 8/epsilon². Actual polynomial,
cross-gradient and radial smoothness discharge the product and chain rules,
giving the full continuous-linear-map derivative

```
DE(v) = (8/epsilon²) •
  ((P(v)*Q(v)) • (DR_epsilon(C(v)) composed with DC(v))
    + (P(v) • DQ(v) + Q(v) • DP(v)).smulRight(R_epsilon(C(v))).
```

V194 supplies a uniform positive L for actual profiles and their derivatives;
V195 supplies a uniform positive M for actual C and DC; V193 supplies a global
positive B for DR_epsilon and the pointwise bound norm(R_epsilon(C))<=norm(C).
The finite product estimates give L²M for the unscaled value and L²M(B+2)
for its derivative. K=8L²M(B+2)>0 bounds both after multiplication by
8/epsilon². All these constants precede every shell, ordered triple, scale
and point. In fact the radial bridge and derivative formula hold for every
real epsilon; only the uniform derivative bound uses epsilon>0.

Physical k/12, both b appearances, both inverse norms, the literal
return-after-outer order, original P,Q,C, cutoff, epsilon powers and the
original sphere are retained through the unchanged imported definitions.
Zeros and profile matches remain included.

The standalone checker uses the genuine V188 compiler graph together with
V193 and V195. Eighteen fresh targets are the sixteen modules pinned by
INPUTS.compiler_modules, EscapeFieldBounds and Audit. V189–V191 are not
compiler imports. V191's release is consumer context only. The checker
verifies all 251 unchanged baseline source/object/log identities and all
34 immutable source/release/context pins. The historical NEXT_TASK navigation
pin is excluded from compiler enforcement and separately checked at freeze.
The offline image pins Lean 4.28.0 and Mathlib
8f9d9cff6bd728b17a24e163c9402775d9e6a365. The checker has no owner-driver
dependency; author writes and builds are separately guarded.

No ordered half-frame coefficient, divergence D, uniform V191 sphere cost,
epsilon optimization, original-weight summation or height transfer is supplied.
The proved actual-height connection remains. Uniform actual H-G transfer,
independent signed every-height control and exact RH implication remain
separate open obligations. No successor runs.

The final fresh combined validation passed at default limits:

```sh
python3 research/candidates/v196-escape-field-bounds/check.py --output .build/v196-author-final --upstream .build/source-rebuild-final-2026-10-31 --docker
```

All eighteen final source/object/log triples equal those of the first complete
successful build. There were no Lean errors or warnings. The second run checks
the strengthened supplier-count guard and clarified metadata; the mathematical
source and audit were unchanged between builds. Evidence retains both build
results, all final logs, comparison, commands and preservation records.

The complete defining-module audit covers eight constants: six public, zero
private, and two generated. The generated constants include
`DesertOctavian.V187.compositeGradientRatio.eq_1` in the earlier namespace and
the sphere endpoint's `_simp_1_1`; both are owned by EscapeFieldBounds and
audited. Only `propext`, `Classical.choice` and `Quot.sound` occur. There are no
admissions, unproved custom axioms, native shortcuts or raised proof limits.
FREEZE.json pins the complete author package. No author jobs remain live.
