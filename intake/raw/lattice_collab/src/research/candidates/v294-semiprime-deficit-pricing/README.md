# V294 finite semiprime deficit and signed pricing

Status: **accepted at the finite G/L and SG/SL scope; release assembly pending**.
[ROOT_ACCEPTANCE.json](ROOT_ACCEPTANCE.json), [REVIEW.md](REVIEW.md) and
[VALIDATION.json](VALIDATION.json) record the exact six-endpoint acceptance.
The historical author record remains `lean_candidate`; root owns final release
registration and canonical promotion. Exact specifications are [INTENDED_G_L.md](INTENDED_G_L.md)
and [INTENDED_SG_SL.md](INTENDED_SG_SL.md). The two mathematical modules are
[SemiprimePricing.lean](SemiprimePricing.lean) and
[SymmetricPricing.lean](SymmetricPricing.lean).

For every real `x >= 256`, let `N = V291.windowN x`,
`smallPrimes x = {p prime : 2 <= p <= floor(sqrt x)}`, and
`partners x p = {r prime : 2 <= r <= N, p*r in V287.blk (2*x) 2}`.
The deficit is `log(p) - g(p)`. Both graphs sum
`(degree(p)*deficit(p) + sum_{r in partners(p)} deficit(r))/p`:
`graphDeficit` uses all small primes, while `symmetricDeficit` uses an arbitrary
finite prime set `P`, with the explicit premise `p <= N` for every `p in P`.
The symmetric graph retains both orientations and square partners.

Every endpoint assumes the original box `0 <= g(n) <= log(n)` for
`1 <= n <= N`, and the exact divisor rows
`sum_{d | m} g(d) = log(m)` for `(N+1)/2 <= m <= N`, with natural division.
Write `J_B` for `V288.endpointMass g (2*x) 2 <= V288.localizationR (2*x) 2`
and `graphBudget x = 512*(1-1/sqrt(2))*(log(4*x)^2+3*log(4*x))`.

| Endpoint in `DesertTargetAudit.V294` | Conclusion | Additional hypotheses |
| --- | --- | --- |
| `graphDeficit_le_endpointMass` (G1) | `graphDeficit <= 512*sqrt(x)*endpointMass` | None |
| `graphDeficit_le_graphBudget` (G2) | `graphDeficit <= graphBudget` | `J_B` |
| `signed_lowPrime_pricing` (L) | `sum u(p)*g(p) <= sum u(p)*log(p) + M*graphBudget` over all small primes | `J_B`, pricing condition below |
| `symmetricDeficit_le_endpointMass` (SG1) | `symmetricDeficit <= 1024*sqrt(x)*endpointMass` | `P` consists of primes at most `N` |
| `symmetricDeficit_le_graphBudget` (SG2) | `symmetricDeficit <= 2*graphBudget` | Same `P`, `J_B` |
| `signed_symmetric_pricing` (SL) | `sum u(p)*g(p) <= sum u(p)*log(p) + 2*M*graphBudget` over `P` | Same `P`, `J_B`, pricing condition below |

Both pricing endpoints allow arbitrary signed `u`, require `M >= 0` and
`p*max(-u(p),0) <= M*degree(p)` on their vertex set, and permit zero degrees.
No affordable value of `M` or bound on the signed logarithmic main sum is
supplied. All original proper prime powers remain in the endpoint mass as
nonnegative unused terms; the graph is not claimed to exhaust that mass.
The full certificate, density/cascade application, LP optimum, TwoWidthBound,
S, I and RH remain outside this unit. The existing actual-height connection
is unchanged.

[FREEZE.json](FREEZE.json) pins 22 unchanged files, SHA-256
`388c7e89f8fc4b442d7fc58921493d41355ff622aabc80f8322097b3a179145f`.
[CombinedAudit.lean](CombinedAudit.lean) inventories both defining modules:
66 owned constants (31 public and 35 generated), exactly one canonical
`declaration` record per constant, with only `propext`, `Classical.choice`
and `Quot.sound`. The raw record retains 631 direct constants and 116
source/object-module identities.

[evidence/BUILD_RESULT.json](evidence/BUILD_RESULT.json) normalizes the retained
author evidence without a Lean run. Its `PASS` means author compilation and
audit only. Seven clean selected records total 38.453388 seconds; all 13
attempts total 71.771398 seconds and retain three failed diagnostic references.
Five base objects were reused for development of the symmetric extension.
The independent nine-target build freshly rebuilt all seven project modules
plus two typed harness modules: every target exited zero, all seven project
objects and raw logs matched, and 66 candidate plus 41 harness constants
passed the permitted-axiom audit. [REPRODUCE.md](REPRODUCE.md) gives a portable recipe.

The frozen log uses structured `V294_OWNED` and `V294_AXIOMS` records.
[evidence/normalize_audit.py](evidence/normalize_audit.py) strictly validates
those records against the canonical author audit and deterministically renders
[evidence/AUDIT_COMPAT.log](evidence/AUDIT_COMPAT.log) for the unchanged verifier.
The compatibility log is explicitly derived metadata, not kernel stdout; it
hash-links the raw log, author audit and renderer. Raw declaration and axiom
order are preserved with exactly one record per owned constant. The raw output,
proofs, frozen parser, acceptance records and release registry remain unchanged.

The reviewer independently regenerated the compatibility log from fresh raw
stdout, producing identical bytes; see [review/COMPAT_REVIEW.json](review/COMPAT_REVIEW.json).
No candidate correction, compilation retry or live review job remains.
