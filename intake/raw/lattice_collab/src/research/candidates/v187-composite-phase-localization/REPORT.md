# V187 actual composite smooth localization

Author verification: PASS; independent review pending. This single 206-line
module proves the requested localization endpoint for the unchanged actual
composite phase. It does not prove decay or any height/RH estimate.

## Exact definitions and acceptance coverage

For arbitrary real `b,i,j : VecR`, the cross-gradient is exactly
`V181.compositeCrossGradientVector b i j`, built from the unchanged V180
orthonormal composite P and input Q. The ambient phase is literally
`V179.physicalCompositePhase b i j (unweigh v)`, identified by V181 with
`(log Q(v)-log P(v))/8`, including total-log zeros.

- `compositeGradientRatio` and `compositePhaseCutoff` define
  `phaseScalarCutoff (norm(C(v))^2 / epsilon^2)` using the unchanged scalar
  bump with inner/outer parameters 1 and 4. Smoothness and range [0,1]
  hold for every epsilon; the zero, one and eventual-zero conclusions
  have the required positive-epsilon premise and thresholds epsilon/2*epsilon.
- `physicalCompositePhase_contDiffAt` proves log smoothness where P,Q are
  nonzero. `localizedCompositeOscillation_contDiff` proves global smoothness
  of the literal cutoff times `exp(+I*(t*phase))`, for every real t. On either
  profile zero stratum, V185 proves C=0 and the cutoff vanishes on a neighborhood.
  No AE regularity statement supplies this step.
- `localizedCompositeOscillation_restrict_sphere` is a pointwise all-shell
  identity on the original ClockSphere. Through V179's exact physical
  restriction and unchanged V180 profiles, it retains physical k/12, both outer
  b occurrences, both inverse norms, and literal R_j after R_i after A_b.
- `localizedCompositeCorrelation` is independently defined by the original
  sphereMeasure integral of cutoff times the actual composite phase exponential.
  Its equality to the ambient restriction integral and its integrability are
  proved explicitly; the definition is not an error subtraction.
- `outerCorrelation_localization_error` bounds the exact V177 correlation
  minus that independent integral by the original sphere probability of
  `norm(C)<=2*epsilon`, for every positive actual n,m, every ordered b,i,j,
  every epsilon>0 and every real t. No profile-nonmatch premise is present.
- `outerCorrelation_localization_error_uniform` reuses the same existential
  V184 constant K>0, independent of n,m,b,i,j,epsilon,t, outside the independent
  V158.outerProfileMatch relation. The bound is exactly
  `K*((m:Real)^8*(n:Real)^8*(2*epsilon))^(1/3840:Real)`.

## Evidence and reproduction

`evidence/BUILD_RESULT.json` records a fresh default-limit PASS for 12 targets
and verification of all 251 unchanged upstream modern source/object/log
identities. `Audit.lean` selects declarations solely by their defining-module
index. It inventories 21 constants: 18 source public, zero source private,
and three generated. All transitive axioms are drawn from propext,
Classical.choice and Quot.sound; no admissions, custom axioms, native proof
shortcuts or raised limits occur. The proof module emits no diagnostics.

The fresh author command is:

```sh
python3 research/candidates/v187-composite-phase-localization/check.py --docker --upstream .build/source-rebuild-final-2026-10-31 --output .build/v187-author-final
```

Use a new empty `.build/v187-*` output for reproduction. The offline image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`;
Lean is 4.28.0 at commit 7e01a1bf5c70fc6167d49c345d3bf80596e9a79b. The checker
pins the dependency environment and all task inputs, and verifies prerequisite
release membership. V186's rpow-limit-specific schema is deliberately omitted;
its source/release hashes are immutable predecessor context, not a mathematical
or compiler dependency. NEXT_TASK's hash is historical navigation only.

`evidence/COMMANDS.json`, `DECLARATIONS.json`, `Audit.log`, all target logs and
`FINAL_LAUNCH.log` retain the detailed evidence. The copied build result/logs
are byte-identical to the successful output files; its .build paths identify
where compilation occurred, while the retained copies supply durable evidence.
The first affected-module iteration also passed; no failed iteration is retained.

## Scope and next action

The source reuses the scalar cutoff and integration patterns of the older pair
unit, but all new composite statements use the actual V179/V180/V181 objects.
No pair endpoint is relabeled. No escape field, manifold derivative, integration
by parts, cost bound, oscillatory decay, height/sign estimate or RH implication
is asserted. Uniform H-G transfer, independent signed every-height control and
the exact RH implication remain separate and open.

Freeze this source/checker/evidence, obtain a fresh independent intended-object
review and fresh reproduction, then root integrates the map and release,
commits this unit and verifies the normal remote push. No successor is started.
