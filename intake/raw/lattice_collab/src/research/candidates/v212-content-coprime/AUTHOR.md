# V212 actual content-coprime profile obstruction (author record)

Evidence level: `lean_candidate`. Independent nonauthor review is pending; this
author record is not acceptance and proves no parent obligation or RH.

The combined author build `.build/v212-author-02/BUILD_RESULT.json` passes all
26 fresh targets (17 V205-V209 modules, 3 V210, 4 V211, ContentCoprime, Audit)
against the 251 hash-verified baseline modules of
`.build/source-rebuild-final-2026-10-31`, in the offline pinned image
`sha256:615d1fbc...` with network none and default proof limits. All 39
immutable INPUTS.json pins match (NEXT_TASK.md is navigation only). Every
non-Audit compiler log is empty. The defining-module audit covers 18 owned
constants of module ContentCoprime: 10 literal public declarations,
0 private declarations and 8 generated `_proof_*` constants. Each depends only
on a subset of propext, Classical.choice and Quot.sound. Audit.log also
records the exact elaborated endpoint statements (`#check`).
`.build/v212-author-01` is a superseded PASS with the identical
ContentCoprime source and an Audit.lean without the two `#check` lines.

## Endpoints (namespace DesertOctavian.V212)

`actual_content_coprime_profile_obstruction (p e m) (hp : p.Prime) (hp2 : p ≠ 2)
(hp3 : p ≠ 3) (hm : 1 ≤ m) (hcop : Nat.Coprime (p ^ e) m) (i : ShellIndex (p ^ e))
(j : ShellIndex m) (h : ∀ y : ClockSphere, sphereFieldNorm (V158.shellMap (p ^ e)
(V211.primePower_one_le p hp e) i y) = sphereFieldNorm (V158.shellMap m hm j y)) :
V206.knownPlane (physicalVec i.val) ∨ (Even e ∧ ∃ u : ShellIndex 1,
i.val = (p : ℤ) ^ (e / 2) • u.val)`.

`actual_content_coprime_odd_profile_obstruction`: the same hypotheses plus
`Odd e`, concluding `V206.knownPlane (physicalVec i.val)`.

Every exponent including e = 0 is covered. There is no p-unit/primitivity
premise on i and no primitivity or prime-power premise on j. The shellMap
positivity argument is the V211 proof term; by proof irrelevance any proof of
`1 ≤ p ^ e` is definitionally equal.

## Proof route

i is written as `V211.contentShellEquiv p e hp z` (surjectivity), so the
original p^e index is the literal assembly `(p:ℤ)^r • d` of a p-primitive
residual coefficient vector d of norm p^k, k = e - 2r. `residual_profile`
moves the whole-sphere profile hypothesis to the residual index via
`V211.content_profile`, keeping the same partner j and the full ClockSphere
quantifier. If k ≥ 1: `five_le_prime_pow` gives 5 ≤ p^k, `coprime_residual`
gives Nat.Coprime (p^k) m, and
`V210.actual_profile_primitive_coprime_obstruction` applies to the residual
index with original coefficient witness d (`latticeVec d = residual.val` by
definition, primitivity from the ContentIndex field). `V211.assemble_physical`
and `knownPlane_smul` (coordinate zeros are stable under every real scalar)
transfer knownPlane back to the literal physical k/12 lift of i. If k = 0:
e = 2r, so Even e and e/2 = r; `unitResidual` builds `u : ShellIndex 1`
directly from d via `V171.coefficientShellEquiv 1` (membership from
latticeN d = p^0 = 1, not a type cast), and `assemble_unitResidual` gives
i.val = (p:ℤ)^r • u.val by `V211.latticeVec_zsmul`. Odd e excludes k = 0.

## Scope limits

Necessary support only: knownPlane is the V206 literal two-coordinate support
condition, not a classification of profile-equal pairs or a realization claim.
The even-exponent norm-one alternative is retained explicitly; nothing is
claimed about whether it is realized against a coprime partner. Original
p^e shell, physical k/12 lift, residual norm-one layer and original weights are
untouched. No weighted signed bound, mixedGate/H-G control, growing-height
statement or RH implication is proved. Actual height and V200-V211 keep their
proved scopes.
