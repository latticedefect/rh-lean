# Accepted V188 actual composite smooth escape

**Lean verified with independent intended-object review.** For arbitrary real
parameters, the independently defined field

    E_epsilon = (8*P*Q/epsilon^2 * phaseScalarQuotient(norm(C)^2/epsilon^2)) • C

is globally smooth and orthogonal to the radius. Cutoff zero implies field
zero; near C=0 or either profile zero it vanishes locally for epsilon>0.
The unchanged profiles P,Q, cross-gradient C and V187 cutoff are retained.

Where P,Q are nonzero, the exact represented phase covector applied to E
equals that cutoff, hence Dphi(E)=chi. This includes stationary C=0 points.
At profile zeros only the stated smooth-field/local-zero laws are asserted.
Exact positive-shell sphere endpoints display the original profiles, physical
k/12, both outer b occurrences, both inverse norms and literal factor order.
No nonmatch or AE premise is required.

[Source](CompositePhaseEscape.lean), [independent review](review/REVIEW.md),
[validation](review/VALIDATION.json), [axiom audit](evidence/Audit.log).
All 13 fresh source/object/log triples match; 251 upstream identities are
checked. All 22 defining-module constants (12 public,
0 private, 10 generated) pass exhaustive transitive axiom checks
at default limits. Only permitted standard axioms occur; no empirical premise.

The already-proved actual-height connection is retained.
Coordinate amplitudes, exponential derivatives, frame sums, IBP, cost/height
estimates, signed control and the exact RH implication remain separate.
This result is an ambient directional identity; no manifold derivative or
oscillatory decay is claimed. Frozen TASK/REPORT preserve the author stage.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v188-composite-phase-escape/check.py --output .build/v188-native
```

Immutable input pins remain enforced; NEXT_TASK is historical navigation.
A focused commit and verified normal push precede a new unit.
