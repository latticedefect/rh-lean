# Accepted V199 original weighted off-profile gate decay

**Lean verified with independent intended-object review.** One C>0 is chosen
before every real X>=2 and every real t with abs(t)>=1, such that

    abs(V176.offProfileGate X t)
      <= C * X^5 * (X^16 / abs(t))^(1/7681:Real).

For every a>0 and eta>0, a T>1 works for every t>=T and every cutoff
2<=X<=(log t)^a, with abs(V176.offProfileGate X t)<=eta. This is the
unchanged original gate, with all prime powers, original Mangoldt/sqrt weight,
taper, exact natural floor, carrier and complete ordered return populations.

V178's shell-three-minus-shell-two identity averages only the outer shell.
The return count left after normalization is shellCard/collisionNormalization.
V198 decay, actual quartic shell growth and collisionNormalization>=2 control
it. Original carrier norm and weight/n majorant yield the finite X^5 bound.
Explicit positive-real power algebra converts it to a log-power envelope;
the existing scalar limit then supplies the actual eventual theorem.
The generic helper's bound premise is discharged by the actual finite theorem.

[GateBounds.lean](GateBounds.lean), [PolylogWindow.lean](PolylogWindow.lean),
[OffProfileGateDecay.lean](OffProfileGateDecay.lean).
[Independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[axiom audit](evidence/Audit.log). All 27 fresh source/object/log triples
match; 251 baseline identities are checked. All 39 constants
across the three defining modules (10 public,
0 private, 29 generated) pass full
transitive axiom audits at default limits using only permitted standard axioms.
Generated declarations in older namespaces are included by defining module.
Actual V178 and V198 supplier branches are retained. No sampled/statistical
premise or replacement gate occurs.

Only the original complementary mixed-history gate is controlled. Original
H-G pair transfer, an independent signed reader bound, baseline sign and
exact RH implication remain separate open duties. Actual height stays proved.
Frozen TASK/REPORT retain the author stage; RELEASE/current STATE register
acceptance. The queued original H-G unit must prove the preserving-unit and
original-integral/pair bridges before consuming V198 on old pairOverlap.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v199-off-profile-gate/check.py --output .build/v199-native
```

In shared motu check the driver before recovery and writes. Immutable pins
remain enforced; NEXT_TASK is historical navigation. A focused commit and
verified normal push precede another unit.
