# Accepted V187 actual composite smooth localization

**Lean verified with independent intended-object review.** For arbitrary real
parameters use the unchanged V180 profiles P,Q and V181 cross-gradient C.
The cutoff chi_epsilon=phaseScalarCutoff(norm(C)^2/epsilon^2) is smooth,
lies in [0,1], vanishes where norm(C)<=epsilon and equals one where
norm(C)>=2*epsilon. It vanishes locally near C=0 for epsilon>0.

For every epsilon>0 and real t, the exact localized exponential
chi_epsilon*exp(+I*t*phi), with phi=(log Q-log P)/8, is globally smooth.
At profile zeros, V185 gives C=0 and local cutoff vanishing; elsewhere the
exact log phase is smooth. No global differentiability premise for log-zero
points or AE-only smoothness inference is used.

An independently defined localized correlation integrates the exact sphere
restriction against the original sphereMeasure. For every positive actual
outer/return shell and ordered triple, its error from V177 outerCorrelation
is at most the sphere measure of norm(C)<=2*epsilon. Outside independent
V158.outerProfileMatch, one K>0 bounds that error by

    K * (m^8*n^8*(2*epsilon))^(1/3840).

K is inherited from V184 and is independent of shells, indices, epsilon and
t. All epsilon>0 and real t, including zero, are covered. Physical k/12,
both b occurrences, both inverse norms, literal factor order and the positive
exponential orientation are retained, including total-log zero strata.

[Lean source](CompositePhaseLocalization.lean), [independent review](review/REVIEW.md),
[validation](review/VALIDATION.json), [complete axiom audit](evidence/Audit.log).
All 12 fresh author/reviewer targets match source/object/log hashes; 251
unchanged upstream identities are checked. All 21 defining-module constants
(18 public, 0 private, 3 generated) pass the exhaustive transitive audit
at default limits with only permitted standard axioms. No empirical premise.

This is a uniform localization error, not a decay rate in height. Escape-field
construction, integration by parts, uniform cost/height, baseline sign,
independent signed control and the RH implication remain open. V186 is the
release predecessor; the mathematical localization suppliers branch from
V179–185 and existing scalar/polynomial/sphere infrastructure.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v187-composite-phase-localization/check.py --output .build/v187-native
```

Frozen TASK/REPORT preserve the author stage; RELEASE/current STATE register
acceptance. Immutable input pins remain enforced; NEXT_TASK is historical
navigation. A focused commit and verified normal push precede a new unit.
