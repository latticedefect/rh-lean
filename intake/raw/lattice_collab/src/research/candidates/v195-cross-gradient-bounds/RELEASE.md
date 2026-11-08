# Accepted V195 actual cross-gradient value and derivative bounds

**Lean verified with independent intended-object review.** One positive
constant is chosen before all positive shells n,m, actual b:ShellIndex m,
ordered i,j:ShellIndex n and points of the original ClockSphere, bounding
both the norm of the unchanged V181 compositeCrossGradientVector and the
operator norm of its first ambient Frechet derivative. The stronger closed
unit ball endpoint is proved too. Profile zeros and
matches are included. Actual smoothness and covector/vector transport are
discharged. Physical k/12, both b appearances, both inverse norms and literal
normalized composite order remain.

V194 supplies actual P,Q values and first/second ambient derivatives;
V181 identifies the exact covector P*dQ-Q*dP with the actual vector under
the original Euclidean inner product. Product and norm transport give the
uniform actual-vector bound. See exact endpoints in
[CrossGradientBounds.lean](CrossGradientBounds.lean).

[Independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[axiom audit](evidence/Audit.log). All 7 fresh source/object/log triples
match; 251 baseline identities are checked. All 11 defining-module
constants (10 public, 0 private,
1 generated) pass complete transitive axiom checks at default
limits using only permitted standard axioms. The genuine compiler branch is
V181 plus V194 and their suppliers, not a chronological V182–193 chain.

Actual escape-field derivative estimates, original ordered coefficients/frame,
uniform composite cost, optimization, original-weight summation, independent
signed control, uniform transfer and exact RH implication remain open.
The actual-height connection remains proved. Frozen TASK/REPORT preserve the
author stage; RELEASE/current STATE register acceptance.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v195-cross-gradient-bounds/check.py --output .build/v195-native
```

In the shared motu workspace check the driver before recovery and writes.
Immutable input pins remain enforced; NEXT_TASK is historical navigation.
A focused commit and verified normal push precede another unit.
