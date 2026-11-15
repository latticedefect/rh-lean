# V319 U3: Jacobi theta definitions, series and transformations

Root accepted the frozen U3 proof gate from the independent source review
(`264714e2`) and fresh-output review (`754fdf2a`). This is a narrow
`lean_verified` ingredient of the owner-requested count project. The E8 theta
identification, equality with E4 and 240·sigma3 shell count remain open. U5a,
V305 and RH receive no acceptance here. The actual-height connection is retained.

In namespace `DesertOctavian.V319`, `V319Theta.lean` defines total complex
functions `theta3 tau := jacobiTheta₂ 0 tau`, `theta4 tau := jacobiTheta₂ (1/2) tau`,
and `theta2 tau := cexp (pi * I * tau / 4) * jacobiTheta₂ (tau/2) tau`.
The sole import is the pinned Mathlib JacobiTheta OneVariable module.

- `hasSum_theta{2,3,4}` and `theta{2,3,4}_eq_tsum` use every integer index and
  require `0 < tau.im`. Theta2 uses `(n+1/2)^2`; theta4 uses integer zpow `(-1)^n`.
- Exact `theta{2,3,4}_S` require `tau != 0` and retain the principal complex
  half-power `(-I*tau)^(1/2)` and the theta2/theta4 swap.
- Eighth-power S laws require `0 < tau.im`, with factor `tau^4` and that swap.
- Add-one T laws hold for every complex tau. The six S/T action restatements
  use actual `UpperHalfPlane`. No omitted mathematical supplier is asserted.

The frozen prologue says only T uses off-half-plane values, although exact S
also covers nonzero complex tau. The source review records this minor prose
qualification; the theorem types and proof bytes remain unchanged.

The accepted fresh run was one controlled attempt, 57.201 seconds, return code
zero. The proof compile and both audits returned zero, with no warnings/errors.
The audit covers 43 complete module constants and 38 named declarations
(3 definitions, 35 theorems). Its axiom union is exactly `propext`,
`Classical.choice`, `Quot.sound`. Lean 4.28.0, Mathlib 8f9d9cff, all nine pinned
package revisions, the offline image and default limits match the author freeze.
The object hash and complete/named/compile logs match retained deterministic
outputs; fresh-run provenance is independently supplied by the accepted review.

The pinned `check.py`, `evidence/BUILD_RESULT.json` (author release02), and
`review/BUILD_RESULT.json` (fresh Codex run) give the checker options, environment,
source hashes and outputs. No rerun is requested. The historical source review's
18 GB / codex-review01 proposal was never the accepted run; its public preamble
explicitly supersedes it with the accepted 22 GB V3 record.

`FREEZE_PUBLIC.json` and `freeze_notes_PUBLIC.json` are new public derivatives.
`PUBLIC_PROVENANCE.json` records every literal replacement and original SHA-256.
The original freeze still pins all 14 historical members, including private
lifecycle files omitted from publication; it is not the public payload inventory.
Ten safe frozen source/evidence files are retained byte-for-byte. The accepted
fresh BUILD_RESULT and review are also copied unchanged. Identical audit source
and logs are shared by hash with author evidence, rather than duplicated.

The raw root cleanup record's false flags are preserved separately from the
corrected lowercase-no-such-object interpretation and successful release.
`review/LIFECYCLE_PUBLIC_V1.json` records those three full hashes and root's
55-identity closure without raw identifiers. The author dev01/release01
missing-cleanup-flag deviations remain; release02 is retained author evidence.
The fresh invalid preflight offset and corrected record remain separately local.

This report, RELEASE, HANDOFF, provenance and public review index are integration
metadata. Publication, metadata checks and credential CI are separate mechanical
gates; this prepared package makes no commit/push/CI claim. Shared SCOPE, U1,
all other units and both RH dependency maps are unchanged.
