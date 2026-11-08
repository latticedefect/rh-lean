# Accepted V190 actual composite frame and divergence

**Lean verified with independent intended-object review.** The unchanged V189
ordered coefficients reconstruct the exact V188 escape field on the unit sphere:

    sum_r sum_s a_rs(y) smul X_rs(y) = E(y).

Every ordered r,s:Fin8 is retained, including diagonal, with the literal half
in a. With explicit nonzero original P,Q, contracting the reconstruction with
the actual V181 phase covector gives exactly the unchanged V187 cutoff.
Regular stationary C=0 is included.

An independently defined finite ambient rotation divergence is continuous:

    D(v) = sum_r sum_s Da_rs(v)[X_rs(v)].

For arbitrary real composite parameters, every epsilon>0, every real t and
EVERY unit sphere point, the exact pointwise identity is

    sum_r sum_s tangentDeriv r s B_rs
      = exp(+I*t*actual_phi) * (D:Complex) + I*t*localizedCompositeOscillation.

Profile-zero strata are included using proved vanishing and zero derivatives.
There is no phase differentiability assertion at profile zeros, extra cutoff,
nonmatch or AE premise. Exact positive-shell restrictions retain the original
profiles, physical k/12, both b appearances, both inverse norms and literal
return-after-outer order. All derivatives are ambient restrictions.

[Source](CompositeRotationDivergence.lean), [independent review](review/REVIEW.md),
[validation](review/VALIDATION.json), [axiom audit](evidence/Audit.log).
All 15 fresh source/object/log triples match; 251 upstream identities are
checked. All 13 defining-module constants (11 public,
0 private, 2 generated) pass exhaustive transitive axiom checks
at default limits, using only permitted standard axioms and no empirical premise.

The actual-height connection remains proved. This unit supplies the pointwise
identity; original-sphere integration, finite/uniform cost, decay, independent
signed control, uniform transfer and exact RH implication remain separate.
Frozen TASK/REPORT preserve the author stage; RELEASE/current STATE register
acceptance. Prior releases remain immutable.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v190-composite-rotation-divergence/check.py --output .build/v190-native
```

Immutable input pins remain enforced; NEXT_TASK is historical navigation.
A focused commit and verified normal push precede another unit.
