# Accepted V183 actual composite arithmetic coefficient separation

**Lean verified with independent intended-object review.** For every positive
outer shell m and return shell n, every actual outer index b and ordered pair
i,j outside the exact V158 whole-sphere profile relation, at least one
coefficient of the unchanged V181 orthonormal cross-gradient satisfies

    |coefficient| >= 1 / (6^16 * (12^4*m*n)^8).

The original-coordinate bound is 1/D, where D=(12^4*m*n)^8. These explicit
clearing denominators are proved; minimality is not claimed. The independently
defined raw integer composite retains the literal product order and both
occurrences of b. Physical k/12 contributes four factors, and the two inverse
shell norms contribute m*n. Degree-eight scaling gives D. The input Q has no
denominator, so C=P*dQ-Q*dP carries one D. A nonzero integer coefficient has
absolute value at least one. Degree fifteen and the additional covector scale
give the factor 6^16 in orthonormal coordinates.

[Arithmetic source](CompositeSeparation.lean), [metric source](CompositeMetric.lean),
[independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[complete axiom audit](evidence/Audit.log). Eight fresh author/reviewer targets
match in source, object and log hashes. All 251 upstream identities are checked.
The complete audit covers both new defining modules: 46 constants, comprising
35 public and 11 generated, with zero private constants. Only permitted
standard axioms occur, at default Lean limits. There is no empirical premise.

This coefficient bound does not assert pointwise or almost-everywhere
nonvanishing, a sphere sublevel estimate, oscillatory decay, uniform cost,
height control, signed control or RH. Frozen TASK/REPORT preserve the author
stage; RELEASE and current STATE register acceptance.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v183-composite-separation/check.py --output .build/v183-native
```

The checker compiles original prior proof paths and both new modules. It
enforces 17 immutable supplier/release pins. The mutable NEXT_TASK hash remains
historical task-selection evidence. A focused commit and verified normal push
precede another proof unit; resolve the actual commit from Git after success.
