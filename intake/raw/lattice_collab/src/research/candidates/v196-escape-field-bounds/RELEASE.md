# Accepted V196 actual escape-field value and derivative bounds

**Lean verified with independent intended-object review.** One positive
constant is chosen before all positive shells n,m, actual b:ShellIndex m,
ordered i,j:ShellIndex n, every epsilon>0 and original ClockSphere points,
bounding both the norm of unchanged V188 compositePhaseEscape and the
operator norm of its first ambient Frechet derivative by K/epsilon².
The stronger closed-unit-ball endpoint is also proved.
Profile zeros, stationary C and matches are included. Physical k/12,
both b appearances, both inverse norms, literal order and cutoff remain.

The exact identity E=(8PQ/epsilon²) smul R_epsilon(C) connects the original
field to V193's radial regularizer. Actual product/chain rules use V194's
profile bounds, V195's C/DC bounds and V193's scale-independent radial
derivative bound, with actual smoothness discharged. There is no assumed
escape-field bound or substituted field. See exact endpoints in
[EscapeFieldBounds.lean](EscapeFieldBounds.lean).

[Independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[axiom audit](evidence/Audit.log). All 18 fresh source/object/log triples
match; 251 baseline identities are checked. All 8 defining-module
constants (6 public, 0 private,
2 generated) pass complete transitive axiom checks at default
limits using only permitted standard axioms. The compiler graph retains
actual V188 and its genuine suppliers plus V193–195; it does not import
V189–191 simply because they precede this result.

The original ordered coefficient/frame estimates, divergence bound and
uniform V191 integral cost remain open. Optimization, original-weight
summation, independent signed control, uniform transfer and exact RH
implication remain separate duties. Actual height remains proved.
Frozen TASK/REPORT preserve the author stage; RELEASE/current STATE register
acceptance.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v196-escape-field-bounds/check.py --output .build/v196-native
```

In shared motu check the driver before recovery and writes. Immutable pins
remain enforced; NEXT_TASK is historical navigation. A focused commit and
verified normal push precede another unit.
