# V288 endpoint mass — source preparation only

Status: complete proof-script draft, **uncompiled and unverified**. This is not
a Lean result, author-build PASS, axiom-audit PASS, independent Lean review or
release. The independent paper review is PASS only at paper-argument scope.

Author task: `/root/v288_source_formalizer`, under root
`01a18975-991e-7943-af13-3845a7477801` and dedicated nonauthoring coordinator
`/root/rh_handoff_coordinator`. The pinned formalizer packet's supplied
normalized SHA-256 was
`6720edab97ff948aaf4d1d78957f62de1b786e4ba59bb386436d423eace8fe65`.
Only this candidate directory was written. Driver revision 5 and check-write
returned exit 0 immediately before each write, using the root session as
CURRENT expressly instructs Codex workers. No grants or compute reservations
were created, no subordinate worker was launched, and no background job exists.

## Deliverables and intended scope

- `EndpointMass.lean`: sole mathematical import `TwistedLocalizationBound`;
  five exact definitions, two necessary helper lemmas and both target proofs.
- `EndpointMassAudit.lean`: uncompiled complete-constant audit, public type and
  definition inspection, supplier types and direct-dependency inventory.
  It emits one transitive axiom record per owned constant, with no duplicate
  endpoint-only print-axioms pass.
- `BUILD_PLAN.md`: minimal three-target fresh-source build and independent
  review route, with explicit unresolved Docker resource/supervision admission.
- `SHA256SUMS`: SHA-256 hashes of these four authored text files, excluding
  itself. It is a source snapshot, not a verification/release manifest.

The mathematical source is intended to prove exactly:

1. For all real `x >= 2`, `w > 1`,
   `endpointMass ArithmeticFunction.vonMangoldt x w <= localizationR x w`,
   where `localizationR` is the unchanged V275 constant.
2. For every `g : Nat -> Real` with `forall n, 0 <= g n` and every bounded
   twist `theta` with `forall n, abs (theta n) <= 1`, for the same real `x,w`,
   `twistedLoad g theta x w <= endpointMass g x w`.

The exact half-open natural-ceiling block is imported from V287. All prime
powers, noninteger real endpoints, empty blocks, same-prime endpoint pairs and
the exact pair weight remain. Edges have `m < n` and `gcd(m,n) > 1`, counted
once. There is no diagonal term, factor two, multiplicativity premise or
prime-power truncation in either target. Nonnegative diagonal charges appear
only in V287's public upper-bound supplier.

No total-deficit theorem, converse equivalence of LP constraints, engine/LP
edit, experiment, signed every-height bound, TwoWidthBound, transfer or RH
implication is claimed. The existing actual-height results are unchanged.

## Source dictionary

The nine explicitly authored constants in `DesertTargetAudit.V288` are:
`edgeSet`, `pairWeight`, `endpointMass`, `twistedLoad`, `localizationR`,
`charge_eq_vonMangoldt_of_gcd`, `endpoint_term_le`,
`endpointMass_vonMangoldt_le`, `twistedLoad_le_endpointMass`.
Generated/private constants, if any, must be enumerated from the compiled
module; no complete-constant count is claimed before compilation.

`charge_eq_vonMangoldt_of_gcd` splits prime powers using V287's
`minFac_dvd_of_gcd` and `vonMangoldt_eq_zero`. `endpoint_term_le` combines that
identity at both endpoints with V287 `weight_le` and charge nonnegativity.
The first target assembles the already-public `pair_sum_le`, `product_sum_eq`,
`card_dvd_le`, `sum_div_minFac_le`, `sum_vonMangoldt_le` and `final_algebra`.
Its local ceiling/log arguments and scalar-sum assembly adapt the frozen
V287 main proof, lines 345–414; upstream lemmas are imported, not redefined
or copied into a replacement development. The second target uses the triangle
inequality and V287 weight nonnegativity, retaining all stated hypotheses.

## Evidence inspected, not rerun

Read project instructions, WORKFLOW/CURRENT, the formalizer packet and pinned
role contract; the exact V288 statement and independent paper review; V275's
paper proof; V287's paper review, frozen mathematical/audit sources and
checker; shared axiom parser and collaboration protocol. Reused the saved
current recovery checkpoint, 106 manifests / 8,460 unchanged files, rather
than rerunning validators under this source-only dispatch. The historical
continuity-helper warnings remain unresolved and unchanged.

The independent paper review's focused duplicate search is reused. This
worker additionally searched the exact V287 candidate and V288 records for
the endpoint theorem/helper names; no existing named Lean implementation was
found there. This is packaging a stronger intermediate endpoint of the frozen
scalar-charge argument, not a new prime-distribution estimate.

The following exact SHA-256 values were read directly from the input files.
Paths below are relative to `/Volumes/data/Projects/motu` unless marked
worktree, in which case they are relative to `.rh-worktrees/lattice-collab`.

| Input | SHA-256 |
| --- | --- |
| `lattice-graph/research/novel-V288-endpoint-mass-2026-11-07/INTENDED_STATEMENT.md` | `9ea04443e4abaf7af4cc0cc989938958040e8fdb74a5d97350d1d60bf88ce425` |
| `lattice-graph/research/novel-V288-endpoint-mass-2026-11-07/review/PAPER_REVIEW.md` | `0f3871c569c40b5d3a098ae492cda68994131d48652db1ca2472f48325a8e407` |
| worktree `research/candidates/v287-twisted-localization-bound/TwistedLocalizationBound.lean` | `1765cf640282c747f1e62d94ba6fa4df33e1995ce082a7bb3459bf6dc9d580c6` |
| worktree `research/candidates/v287-twisted-localization-bound/check.py` | `2eb4b436607266993c1f35d463185f3634e311d9cb6cfa06529e5a2af9552dd7` |
| worktree `research/candidates/v287-twisted-localization-bound/Audit.lean` | `a6145c4d3fda167ed34a23c8cedc2ec5f283ec539df1ea37075262548930e0e5` |
| worktree `tools/axiom_records.py` | `4d1ff02e9a18eb1b21fe8443577a24aaabac57140e5f08dde715ac8b8657a5b4` |
| worktree `lake-manifest.json` | `e3ce02d32872a6142e5db68c9ef1766b4ffa59758068a95186bdfed926749942` |
| worktree `lean-toolchain` | `db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028` |

Frozen V287's specified committed source identity is
`e7ace351085e57a6037b5b74ef4919d1111a0a8f`; its file hash above is the local
identity checked in this task. No Git operation or upstream write was made.

## Remaining compiler, audit and review work

There has been no Lean invocation, import execution, Docker invocation,
runtime/module load, test, validator or numerical computation. Source reading,
guard commands, isolated text edits and file hashing are the only operations.
Thus elaboration, tactic success, empty compiler logs, generated inventory,
axiom records and build reproducibility are all pending, including the audit
module's own compilation. No author checkpoint is promoted by this handoff.

Root's exact next action is to review these sources and the admission plan,
resolve the separate Docker whole-family accounting/supervision gate, and
save an explicit bounded build/checker task if admitted. Then compile frozen
V287 and both V288 modules into fresh objects, perform the unchanged strict
parser/acceptance checks, freeze source/object/log evidence, and commission
fresh independent nonauthor Lean review. The formalizer starts no successor.
