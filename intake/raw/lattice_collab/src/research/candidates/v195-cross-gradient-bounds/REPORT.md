# V195 uniform actual cross-gradient bounds

Status: `lean_candidate`, awaiting independent intended-object review.

`CrossGradientBounds.lean` proves one M>0 before every positive n,m,
every actual b:ShellIndex m, ordered i,j:ShellIndex n, and every original
ClockSphere point. It bounds both the norm of the unchanged V181
`compositeCrossGradientVector (physicalVec b.1) (physicalVec i.1)
(physicalVec j.1)` and the operator norm of its first ambient Frechet
derivative. A stronger closed-unit-ball endpoint is explicit. There is no
nonmatch, nonzero-profile, per-triple constant or assumed derivative bound.

V181 identifies the actual covector as P*dQ-Q*dP. Baseline polynomial
HasFDerivAt identifies those polynomial differentials with the actual
ambient fderiv. Polynomial smoothness and ContDiff.fderiv_right discharge
the differentiability needed for the exact covector derivative

```
P(v) • D²Q(v) + dP(v).smulRight(dQ(v))
  - (Q(v) • D²P(v) + dQ(v).smulRight(dP(v))).
```

The unchanged vector is globally smooth by its polynomial coordinate
expression, reproducing V187's short argument under V195 without a
chronological import chain. V181's exact innerSL identity identifies the
actual covector norm with the vector norm. Differentiating that identity
proves Dcovector = innerSL composed with Dvector; pointwise innerSL norm
preservation and both operator-norm inequalities give equality of their
operator norms. No surrogate-vector estimate or unproved norm conversion
is substituted for the requested C/DC bounds.

The finite product estimate gives 2*L^2 for the value and 4*L^2 for the
derivative from six profile-jet bounds. The uniform closed-ball theorem
consumes V194's unconditional actual-shell supplier and chooses M=4*L^2
before all shell indices and points. L>0 proves M>0. The original-sphere
endpoint follows from norm(v)=1 and keeps the ambient derivative.
The exact V180 P,Q and V181 vector retain physical k/12, both b appearances,
both inverse norms, literal return-after-outer order, all zeros and all
profile matches. No shell-dependent compactness is introduced.

The final fresh default-limit validation passed:

```sh
python3 research/candidates/v195-cross-gradient-bounds/check.py --output .build/v195-author-final --upstream .build/source-rebuild-final-2026-10-31 --docker
```

Seven targets compile from source: OuterCorrelation, CompositePhase,
CompositePolynomial, CompositeDifferential, ActualProfileJets,
CrossGradientBounds, and Audit. The genuine graph imports V181 and V194,
with no V182-V193 compiler chain. The offline pinned image uses Lean 4.28.0
and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. The checker verifies
251 unchanged upstream source/object/log identities and nineteen immutable
source/context pins. NEXT_TASK remains historical navigation, also checked
at freeze. The standalone checker has no owner-driver dependency; every
author mutation/build was separately guarded.

The evidence directory records the complete defining-module enumeration,
transitive axiom results, final fresh build, affected build correspondence,
all iteration diagnostics, exact commands and preservation checks. All
11 defining-module constants (10 public, zero private and one generated)
across every namespace are covered.
Only permitted standard axioms occur, and the final Lean logs have no
warnings. No admissions, custom axioms, native shortcuts or raised limits
are used. FREEZE.json pins the author artifacts for independent review.

Independent review and root release integration remain. This unit supplies
no bounds for E, ordered half-frame coefficients or divergence D, and no
uniform V191 integral cost, epsilon optimization, original-weight sum or
height transfer. The proved actual-height connection remains. Uniform
actual H-G transfer, independent signed every-height control and the exact
RH implication remain distinct open obligations. No successor runs.
