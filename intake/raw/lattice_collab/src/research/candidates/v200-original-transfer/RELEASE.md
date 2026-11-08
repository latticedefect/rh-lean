# Accepted V200 original H-G uniform transfer

**Lean verified with independent intended-object review.** One C>0 precedes
all real X>=2 and all real t with abs(t)>=1, such that

    abs(actualReturnGate X t - originalMangoldtGate X t)
      <= C * X^5 * (X^16 / abs(t))^(1/7681:Real).

For every a>0 and eta>0, a T>1 works for every abs(t)>=T and every
2<=X<=(log(abs(t)))^a, giving absolute discrepancy<=eta. The requested
positive-height window is also explicit. H and G are the unchanged actual
fullNormRatioReturn gate and original weighted cosine gate in ActualGate.

Physical shell-one unit transport identifies its sphere map and preserves
the full profile. Exact measure-preserving substitution identifies the
original outerCorrelation with pairOverlap(conj i,j). The full-profile
predicate iff, conjugate reindexing and V198 at m=1 supply actual old-pair
decay. Quartic complete-shell bounds, the original amplitude discrepancy
with its factor1/2 and the original weight/n majorant give X^5.
V199's window helper is instantiated with the actual proved discrepancy;
no conditional pair-bound or generic helper premise remains.

Physical k/12, full original sphere and total clocks including zeros,
literal map order, all ordered pairs, original normalization, every prime
power, Icc2 floor(X), Mangoldt/sqrt weight and taper are retained.

[UnitPairBridge.lean](UnitPairBridge.lean), [PairDecay.lean](PairDecay.lean),
[WeightedTransfer.lean](WeightedTransfer.lean), [OriginalTransfer.lean](OriginalTransfer.lean).
[Independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[axiom audit](evidence/Audit.log). All 28 fresh source/object/log triples
match;251 baseline identities checked. All 27 defining-module
constants (14 public,0 private,
13 generated) pass full transitive audits using only
permitted standard axioms at default limits. All namespaces are covered.
No sampled/statistical premise or substitute observable occurs.

This closes the original uniform transfer at the displayed scope.
Independent signed-height control, baseline sign and exact RH implication
remain open; the already proved actual-height connection is preserved.
Frozen TASK/REPORT retain author stage; RELEASE/current STATE record acceptance.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v200-original-transfer/check.py --output .build/v200-native
```

In shared motu check the driver before recovery and writes. Immutable pins
remain enforced; NEXT_TASK is historical navigation. Focused commit and
verified normal push precede another unit.
