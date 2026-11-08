# Accepted V185 actual composite phase regularity

**Lean verified with independent intended-object review.** For arbitrary real
parameters b,i,j, use the unchanged V180 orthonormal composite/input profiles
P,Q and the unchanged V181 vector C=P*dQ-Q*dP. The new pointwise laws are:

- P,Q are nonnegative everywhere. At a zero of either profile, its polynomial
  differential vanishes and C=0.
- C(v)≠0 implies P(v)>0 and Q(v)>0.
- The exact polynomial identity sum_r X_r*C_r=0 holds, and evaluation gives
  inner_R v C(v)=0 everywhere.
- On C(v)≠0, the ambient differential of the actual physical composite phase
  composed with unweigh has covector (8*P(v)*Q(v))⁻¹ • innerSL_R C(v).
  Its representing vector is orthogonal to the radius.

The sphere endpoints retain every positive actual shell, physical k/12,
literal return-after-outer order, both b occurrences and both inverse norms.
They identify the original sphere profiles in the denominator. The existing
V181 theorem supplies exact equality of the restricted phase functions;
no duplicate restriction theorem was introduced. These pointwise implications
need no whole-profile nonmatch or sphere-measure premise. C≠0 remains the
phase differentiability condition.

[Lean source](CompositePhaseRegularity.lean), [independent review](review/REVIEW.md),
[validation](review/VALIDATION.json), [complete axiom audit](evidence/Audit.log).
Six fresh original-path author/reviewer targets match in source/object/log
hashes. All 251 upstream identities are checked, and the complete defining-
module audit includes public, private and generated constants, using only
permitted standard axioms at default limits. No empirical premise occurs.

This is an ambient differential and exact function restriction, not a proved
manifold derivative. No unrestricted differentiability-at-C=0 or measure-zero/AE statement,
oscillatory decay, uniform cost, signed height control or RH claim is made.
V184's sphere sublevel law remains a separately verified supplier; it is not
needed to prove these pointwise identities. Frozen TASK/REPORT preserve the
author stage; RELEASE/current STATE register acceptance.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v185-composite-phase-regularity/check.py --output .build/v185-native
```

The checker freshly compiles the actual V177/V179/V180/V181 dependencies and
the new module. Immutable suppliers remain pinned; NEXT_TASK's recorded hash
is historical navigation. A focused commit and verified normal push precede
another proof unit; resolve the actual commit from Git after success.
