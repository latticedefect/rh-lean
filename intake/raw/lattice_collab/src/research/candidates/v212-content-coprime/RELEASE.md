# Accepted V212 content-coprime whole-profile obstruction

**Lean verified with independent intended-object review.** V212 proves that for every prime p with p!=2 and p!=3, every exponent e, including 0, every m>=1 with Nat.Coprime (p^e) m, every original i:ShellIndex(p^e) with no p-unit or primitivity premise and every j:ShellIndex m with no primitivity or prime-power premise, equality of the sphereFieldNorm profiles of V158.shellMap (p^e) i and V158.shellMap m j at every y:ClockSphere implies V206.knownPlane (physicalVec i.val) or (Even e and i.val=(p:Int)^(e/2)•u.val for some u:ShellIndex 1); for odd e it implies V206.knownPlane (physicalVec i.val). The proof composes V211 content descent, content_profile and the literal physical k/12 scaling assemble_physical with V210 actual_profile_primitive_coprime_obstruction on the p-primitive residual of positive exponent; knownPlane is stable under every real scalar and the zero residual exponent yields the norm-one shell element directly. The even-exponent norm-one alternative is retained explicitly; it is not an identity-profile characterization, support sufficiency claim or partner classification. This is necessary first-lift support only. The original p^e shell, physical k/12 lift, residual norm-one layer and original prime-power weights, taper and carrier phase are unchanged. No weighted signed bound, mixedGate or H/G control, growing-height statement or RH implication follows. Actual height and V200-V211 retain their proved scopes; the independent signed bound and exact growing-height RH implication remain open.

One owned mathematical module, ContentCoprime, composes V211 content descent
and profile invariance with V210 primitive coprime whole-profile confinement,
with proved real-scaling, residual coprimality, prime-power lower-bound and
norm-one residual helpers. Twenty-four V205-V211 candidate dependency modules
are freshly rebuilt from their immutable pinned sources with ContentCoprime and
Audit. Only the ContentCoprime defining module determines the owned inventory,
including private and generated constants. No exact external calculation is a
Lean premise.

[ContentCoprime.lean](ContentCoprime.lean).
[Independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[complete axiom audit](evidence/Audit.log).
All 26 fresh source/object/log triples match; 251 baseline module
identities match. All 18 defining-module constants
(10 public, 0 private,
8 generated) pass complete standard-axiom audits at default
limits, including generated constants. No empirical premise occurs.

The even-exponent alternative, i equal to (p:Int)^(e/2) times an element of
the norm-one shell, is retained explicitly; V212 makes no claim about whether
it occurs against a coprime partner, and odd exponents exclude it. This is
necessary first-lift support only, with no full-profile sufficiency or partner
classification. The complete original carrier-weighted mixedGate bound,
signed H/G moving-height upper control and exact RH implication remain open.
Actual height and V200-V211 stay proved.

Frozen author/discovery artifacts retain author-stage history; RELEASE/current STATE record
acceptance. No successor is launched by integration.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v212-content-coprime/check.py --output .build/v212-native
```

In shared motu, check the driver before recovery and every write. Immutable
pins remain enforced; NEXT_TASK is historical navigation. Focused commit and
verified normal push precede any further proof unit.
