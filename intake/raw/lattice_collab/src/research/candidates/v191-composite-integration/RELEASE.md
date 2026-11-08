# Accepted V191 actual composite sphere integration and finite cost

**Lean verified with independent intended-object review.** Integrating the
unchanged ordered divergence identity on the original probability sphere gives

    I*t*localizedCompositeCorrelation
      = -integral exp(+I*t*actual_phi) * (D:Complex).

The generic weighted integrand is proved integrable through profile zeros;
no false smoothness premise is imposed on the total-log phase. Exact actual
positive-shell restrictions retain the original phase, physical k/12, both b
appearances, both inverse norms and literal return-after-outer order.
The identity holds for every epsilon>0 and every real t, including zero.

The derivative cost is independently defined on the same sphere by

    compositeEscapeCost = integral |D|.

Integrability and nonnegativity are proved for arbitrary real parameters and
all real epsilon. The actual localized correlation satisfies

    |t| * norm(localizedCompositeCorrelation) <= compositeEscapeCost.

Only division requires t!=0. Every actual triple then satisfies the original
correlation bound by its exact localization-error measure plus cost/|t|.
Outside the independent whole-sphere profile match, one K>0 gives

    norm(outerCorrelation)
      <= K*(m^8*n^8*(2*epsilon))^(1/3840) + compositeEscapeCost/|t|.

All positive shells and ordered triples remain; no additional cutoff, changed
measure or empirical premise appears. The cost has no supplied uniform bound.

[Source](CompositeIntegration.lean), [independent review](review/REVIEW.md),
[validation](review/VALIDATION.json), [axiom audit](evidence/Audit.log).
All 16 fresh source/object/log triples match; 251 upstream identities are
checked. All 11 defining-module constants (10 public,
0 private, 1 generated) pass exhaustive transitive axiom checks
at default limits, using only permitted standard axioms.

Uniform cost in shells/cutoff scale, optimization, original-weight summation,
independent signed control, uniform transfer and exact RH implication remain
open. The actual-height connection remains proved. Frozen TASK/REPORT preserve
the author stage; RELEASE/current STATE register acceptance.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v191-composite-integration/check.py --output .build/v191-native
```

Immutable input pins remain enforced; NEXT_TASK is historical navigation.
A focused commit and verified normal push precede another unit.
