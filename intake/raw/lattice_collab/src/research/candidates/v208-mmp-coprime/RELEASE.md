# Accepted V208 nontrivial-sign primitive coprime obstruction

**Lean verified with independent intended-object review.** V208 proves the (-,-,+) actual p-local primitive coprime support obstruction and a common necessary-support corollary for all three nontrivial linked signs. For p prime with p!=2 and p!=3, e natural, n=p^e>=5, m>=1 with Nat.Coprime n m, actual original ShellIndex n/m elements i,j and an original integer coefficient witness c with latticeVec c=i.1 and some c_k not divisible by p, exact V205.linkedTransport (physicalVec i.1) (physicalVec j.1) n m false false forces V206.knownPlane (physicalVec i.1). The physical k/12 lift is supported in one of (0,7), (3,6), (1,5), (2,4). A={0,1,5,7} recovers 2*c; B={2,3,4,6} recovers 6*c. The prime exclusions are source-derived and explicit, not classified. Using V206 (-,+,-), V207 (+,-,-) and this (-,-,+) result, the common corollary assumes s2=false or s3=false and the corresponding full linkedTransport s2 s3, with the same conclusion. It excludes the all-positive true,true branch explicitly. The original coefficient premise is p-local, weaker than gcd-one primitivity. The partner has no primitivity or prime-power premise and may have any positive coprime norm. This is necessary coordinate support only. No identity-profile corollary, support sufficiency, exceptional-prime classification, all-positive fiber law, imprimitive coupling, full partner classification, complete carrier-weighted signed sum, independent mixedGate estimate or exact RH implication is proved. Prior actual height and V200-V207 results remain proved; discovery certificates and the V206 all-positive fiber argument retain their paper/exact-external scope.

The proof combines the specified-sign support cuts with exact original-lattice
coordinate recovery and prime-power divisibility. Original physical k/12
scaling, coefficient primitivity and both norm quantifiers are retained.
All three mathematical source modules are linked below. The three V205, four
V206 and three V207 imports are freshly built dependencies; only the three V208
defining modules determine the owned constant inventory, including generated
constants. The A cut recovers 2*c and the B cut recovers 6*c. The common corollary
uses the explicit hypothesis s2=false or s3=false, excluding all-positive. Both
excluded primes remain explicit. External
symbolic calculations and finite discovery screens are not Lean premises.

[MMPCoordinates.lean](MMPCoordinates.lean), [MMPCoprime.lean](MMPCoprime.lean), [MMPLattice.lean](MMPLattice.lean).
[Independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[complete axiom audit](evidence/Audit.log).
All 14 fresh source/object/log triples match; 251 baseline module
identities match. All 57 defining-module constants
(37 public, 0 private,
20 generated) pass complete standard-axiom audits at default
limits, including generated constants. No empirical premise occurs.

Actual height and V200-V207 remain proved. The all-positive branch, exceptional
primes 2 and 3, small norms, imprimitive inherited couplings, the complete weighted shell law,
the independent signed mixed-reader lower bound, signed H/G upper control
and exact moving-height RH implication remain separate. No identity-profile
corollary or sufficient collision classification is asserted.

Frozen author/discovery artifacts retain author-stage history; RELEASE/current STATE record
acceptance. No successor is launched by integration.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v208-mmp-coprime/check.py --output .build/v208-native
```

In shared motu, check the driver before recovery and every write. Immutable
pins remain enforced; NEXT_TASK is historical navigation. Focused commit and
verified normal push precede any further proof unit.
