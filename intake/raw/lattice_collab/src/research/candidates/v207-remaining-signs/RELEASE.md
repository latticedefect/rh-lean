# Accepted V207 actual primitive coprime obstruction

**Lean verified with independent intended-object review.** V207 proves the specified (+,-,-) actual p-local primitive coprime support obstruction. For p prime with p!=2 and p!=3, e natural, n=p^e>=5, m>=1 with Nat.Coprime n m, actual original ShellIndex n/m elements i,j and an original integer coefficient witness c with latticeVec c=i.1 and some c_k not divisible by p, the exact V205.linkedTransport (physicalVec i.1) (physicalVec j.1) n m true false forces V206.knownPlane (physicalVec i.1). The physical k/12 lift is supported in one of (0,7), (3,6), (1,5), (2,4). A={0,2,4,7} recovers 3*c, while B={1,3,5,6} recovers 2*c; the two exceptional primes are explicitly excluded, not classified. The original coefficient premise is p-local, weaker than gcd-one primitivity. The partner has no primitivity or prime-power premise and may have any positive coprime norm. This is necessary coordinate support only. No identity-profile corollary, support sufficiency, exceptional-prime classification, other sign, small norm 2/3, imprimitive coupling, full partner classification, complete carrier-weighted signed sum, independent mixedGate estimate or exact RH implication is proved. Prior actual height and V200-V206 results remain proved; discovery certificates retain exact-external scope.

The proof combines the specified-sign support cuts with exact original-lattice
coordinate recovery and prime-power divisibility. Original physical k/12
scaling, coefficient primitivity and both norm quantifiers are retained.
All three mathematical source modules are linked below. The three V205 and
four V206 imports are freshly built dependencies; only the three V207 defining
modules determine the owned constant inventory, including generated constants.
The A cut recovers 3*c and the B cut recovers 2*c; both excluded primes remain
explicit. External
symbolic calculations and finite discovery screens are not Lean premises.

[PMMCoordinates.lean](PMMCoordinates.lean), [PMMCoprime.lean](PMMCoprime.lean), [PMMLattice.lean](PMMLattice.lean).
[Independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[complete axiom audit](evidence/Audit.log).
All 11 fresh source/object/log triples match; 251 baseline module
identities match. All 56 defining-module constants
(36 public, 0 private,
20 generated) pass complete standard-axiom audits at default
limits, including generated constants. No empirical premise occurs.

Actual height and V200-V206 remain proved. Other signs, exceptional primes 2
and 3, small norms, imprimitive inherited couplings, the complete weighted shell law,
the independent signed mixed-reader lower bound, signed H/G upper control
and exact moving-height RH implication remain separate. No identity-profile
corollary or sufficient collision classification is asserted.

Frozen author/discovery artifacts retain author-stage history; RELEASE/current STATE record
acceptance. No successor is launched by integration.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v207-remaining-signs/check.py --output .build/v207-native
```

In shared motu, check the driver before recovery and every write. Immutable
pins remain enforced; NEXT_TASK is historical navigation. Focused commit and
verified normal push precede any further proof unit.
