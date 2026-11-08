# Independent V291 core E/D review

**PASS at endpoints 1–3 only.** Reviewer `/root/v291_independent_review` is not the
author. This verdict combines source semantic review, a new kernel build, complete
named transitive axiom checks, and independently written typed acceptance checks.
It authorizes no canonical promotion, commit, or extension to P/C/F or RH.

The reviewed freeze is `aba784079c06ff753cbf48d0ec8d2c977fbab97a07ff4ce024af5ec7ce180c6c`.
All 18 pins were checked before and after the fresh build. Mathematical sources:

| Source | SHA-256 |
|---|---|
| EndpointCoeffDeficit.lean | 229a72f2c0da5e8f323d0638adc98e035a2e135109182554c291da25c260be2a |
| EndpointBounds.lean | 578cc76fe3964c773655664610dae81bc27ed8334a5f44e61bc97956ba7eefec |
| EndpointAudit.lean | c4e836b10704df83583eb0a5fdb55fb265947e28d6d179b8d38b09fd98cd9562 |
| V287 TwistedLocalizationBound.lean | 1765cf640282c747f1e62d94ba6fa4df33e1995ce082a7bb3459bf6dc9d580c6 |
| V288 EndpointMass.lean | b7c7e931f11eeacf6f846978c9717654ff8f10bdbd24cd2947c7093f29b310af |

The source review used original specification `830e2141…`, preserved verbatim in
`../evidence/ORIGINAL_INTENDED_STATEMENT.md`, and acceptance scope `c81a35f5…`.
The sole definition correction is explicitly parenthesizing `(Real.log p - g p)`
inside the primeDeficit summation, as the original mathematical prose requires.
The original file is unchanged. No intended hypothesis is weakened.

## Source semantics

The four definitions in EndpointCoeffDeficit lines 17–30 are the intended actual
objects. V287.blk is the literal natural interval `Ico ceil(x) ceil(w*x)` with
membership exactly `x <= n < w*x`, including nonintegral real endpoints. V288
uses precisely the unordered edges `m<n`, `gcd(m,n)>1`, pair weight
`(sqrt(n)-sqrt(m))/(m*n)`, and the unchanged localizationR expression.

* `endpointCoeff_nonneg`, `endpointCoeff_eq_zero_of_not_mem`, and
  `endpointMass_eq_sum_endpointCoeff` prove endpoint 1. The incident-weight split
  treats each edge once at each endpoint; exchanging summation variables introduces
  no factor two. These statements hold for unrestricted real x,w, which is stronger
  than the requested admissible-block scope.
* `endpointCoeff_composite_lower` proves
  `1/(256*sqrt(2)*minFac(n)*sqrt(x)) <= endpointCoeff x 2 n` for every real x>=128
  and every nonprime n in the actual width-two block. The scale lemma proves
  `minFac(n)^2 <= n` and `8*minFac(n) <= x`. The remote quarter is exactly
  `[7x/4,2x)` when n<=3x/2 and `[x,5x/4)` otherwise. The quotient-interval
  injection proves the multiple count, rather than enumerating finitely many x.
  Every selected partner is distinct, in the block, noncoprime, and separated by
  at least x/4. The square-root gap, positive denominators, and count give the
  stated constant. Proper prime powers are retained by the nonprimality premise.
  `endpointCoeff_composite_uniform` and `endpointCoeff_composite_four` give exactly
  `1/(512*x)` and `1/(1024*x)`. The width-four proof covers its two real halves
  and uses nonnegative coefficient monotonicity, without an endpoint gap.
* `joint_deficit_le_endpointMass` and `joint_deficit_le_localization` prove endpoint
  3 with the original box on 1..N, N=ceil(4x)-1, W rows `(N+1)/2..N`, and the latter
  theorem's explicit J hypothesis on the block `[2x,4x)`. The box proves g(1)=0.
  `upper_block_mem_row` proves the exact natural row endpoints for real x;
  `twice_lower_mem_upper` places each 2p in that block. `divisors_two_mul_prime`
  enumerates the actual Nat.divisors set, and p>2 makes 1,2,p,2p distinct where
  the row is summed. `twice_prime_row` retains
  `g(2p)=log(p)-g(p)+(log(2)-g(2))`.
  `minFac_twice_prime` and `endpointCoeff_twice_lower_prime` supply the stronger
  `1/(1024*sqrt(x))` coefficient. The map p->2p is injective; the nonnegative box
  and coefficients justify extending its image sum to the complete upper block.
  The common offset `card(lowerPrimes x)*(log(2)-g(2))` is present throughout.
  `localizationR_two_scaled` establishes the exact final constant
  `1024*(1-1/sqrt(2))*((log(4x))^2+3*log(4x))`.

No imported premise assumes a signed prime estimate. J remains a stated restriction
on arbitrary g; the intermediate mass estimate needs no J. The unchanged V288
theorem supplies J for actual vonMangoldt, but this unit makes no new full-feasibility
or absolute signed-objective claim. Standard Mathlib arithmetic, finite-sum, order,
logarithm and square-root infrastructure formalizes the displayed arguments.

## New build and audit evidence

Root admitted exactly REBUILD_PLAN `6f289f52…` and runner `f34eab1d…` in
`ROOT_ADMISSION.json`. A previously nonexistent `run/objects` was populated
sequentially from V287, V288, both mathematical candidate sources, EndpointAudit,
ExpectedSurface, and ExpectedSurfaceAudit. Each invocation was the pinned Lean
binary with `-j1 -o OUTPUT SOURCE`; no raised limits, downloaded tools, or cache
writes were used. Every invocation exited 0. All seven logs have no warning/error;
the five proof/typecheck logs are empty. All five upstream/candidate object hashes
are **bit-identical to the author**; this is a comparison after independent rebuilding.

`INDEPENDENT_BUILD.json` (`7702187a152764cddc2c5a89814358ef9aa3a535e0f1ca1d27ccb61ae279f6b2`)
records exact argv, source/object/log hashes, version, inventories, and axioms.
Lean is 4.28.0, arm64 Darwin, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`;
binary hash `2974847f…`. Mathlib revision is
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Native preparation `08c50af5…` was
reused unchanged: its dependency-inventory pins and all 109 standard direct-module
source/object identities matched, plus two freshly rebuilt project suppliers.
The upstream compiled Mathlib cache was source-matched to that preparation;
it was not rebuilt in this review.

The fresh environment inventory identifies all **95** mathematical-module constants
(32 public source, 5 private source, 58 generated), with **exactly one** transitive
axiom record each and no extras. Their names, module memberships, 696 direct
dependencies and 111 direct-module identities match the frozen author audit.
Only `propext`, `Classical.choice`, and `Quot.sound` occur. The unchanged parser
`tools/axiom_records.py` (`4d1ff02e…`) was used. Source inspection additionally
found no admissions, custom unproved axioms, native shortcuts, or raised limits.

The independently authored `ExpectedSurface.lean` (`1fb176bd…`) proves four
definition equalities by rfl and checks the exact intended propositions, including
the strong minFac estimate, both width consequences and both deficit bounds.
Its separate imported-module audit covers **21** constants: 19 source declarations
and the generated `expectedPrimes._proof_1` and `expectedWindow._proof_1`.
Each has exactly one allowed-axiom record. These typed checks supplement the source
review and 95-constant audit; they do not replace the repository verifier.

The build took 39.212 seconds; wrapper wall time was 41.237 seconds. The admitted
limits were 16 GB, one thread, 900 seconds, shared cap 90 GB. Sanitized
`RUNTIME.json` records wrapper exit 0 and sampled process-family peak
1,046,209,048 bytes, not an instantaneous peak guarantee. No review job, shared
claim, kernel lock or legacy lock remained. Raw reservation tokens are excluded.

## Remaining scope and handoff

No correction is required for core endpoints 1–3. P/C/F remain outside this Lean
unit. No LP optimum, converse, absolute prime/W bound, TwoWidthBound, signed node S,
moving-height implication I, or RH consequence is established. The existing
actual-height/uniform-transfer connection is preserved.

Root owns unchanged repository verification, canonical acceptance/registration,
release records, commit/push and CI. The coordinator owns the durable dependency
map and next task. This reviewer changed only the assigned new review directory;
no frozen mathematical source, original specification, verifier, map, or STATE
was edited. Root's successful repeated recovery (107 manifests/8493 unchanged
files) was reused, without a duplicate corpus audit.
