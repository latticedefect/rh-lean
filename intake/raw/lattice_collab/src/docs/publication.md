# Publication record — 31 October 2026

Target: private `seth-schultz/lattice-collab`, branch `seth-gh-2026-10-31`.
Base: `main` at `3880f16259e2b1e4d725f68639817f195883350e`.
Authenticated GitHub account: `seth-schultz` (user ID 86801355).

The export preserves the mathematical frontier V176. No source proof or
canonical original-workspace state was changed. It is a focused development
snapshot, not a completed RH proof or a copy of every historical research file.

## Repository rules checked

The active [Main review with Seth PR exception ruleset](https://github.com/seth-schultz/lattice-collab/rules/25346337)
targets `main`. It requires a pull request, one approval, dismissal of stale
reviews, approval after the latest push and resolved review conversations.
The owner's exception applies within pull requests; it is not a direct-push
bypass. Legacy main protection also requires the strict **Secret scan** check,
enforces administrators and prohibits force pushes/deletion. Commit signatures
and linear history were not required. No rule matched the requested new branch.

This publication creates the requested branch from main. It does not merge
unrelated branches, push to main, force push or alter the credential policy,
hooks, scanner configuration or secret-scanning workflow. Future merges must
check the then-current rules and follow review requirements.

## Acceptance checks

| Check | Result |
| --- | --- |
| Fresh source compilation | **PASS: 369 main + 3 Prime targets; zero warnings** |
| Complete declaration coverage | **PASS: 8,993 module roots**, including 2,313 legacy roots checked by one shared union |
| Axiom output | **PASS: 9,816 named reports + 6,680 individual complete reports + the legacy union**; only `propext`, `Classical.choice`, `Quot.sound` |
| Pinned environment | Lean 4.28.0 exact commit and all nine locked dependency revisions checked |
| Independent build review | Every completed object, compiler log and generated audit checked against its recorded hash and scope |
| Portable provenance | All 145 claims, original source/evidence identities and mapped branches retained at their recorded evidence levels |
| Prime software | 16 tests, 21 exact checks and byte-identical re-emission of the 85-check Lean example |
| Repository security | Existing staged and all-ref history Gitleaks checks pass; security policy and workflow unchanged |

Exact records are under [portable-build evidence](../evidence/portable-build/),
[software checks](../evidence/software-checks/RESULT.json) and the
[independent package review](PACKAGE_REVIEW.md). The main source-selection
inventory's `fresh_build_status` is its immutable export-time field; the new
completed build results are separate evidence.

The full source build used the pinned local Linux ARM64 image, offline and with
fresh project objects. The published native Lake configuration was independently
smoke-tested against the locked packages. No project object, Mathlib cache or
local image is required in the Git checkout; the native route rebuilds sources.

The initial parser/audit continuation preserved and rechecked previously
compiled fresh objects; no historical project object supplied this build.

The original workspace recovery passed 63 manifests / 5,725 unchanged files.
The portable provenance check is a separate scope: all 145 exact claim records,
531 seeds, five recovered sign groups, three RH interfaces, 16 signed-map rows,
18 structural rows, 14 ascent rows and 16 next-task lookup sources. It checks included bytes
and explicitly accounts for omitted historical manifest members.

The language software tests pass (16 tests); exact rational execution passes
21 checks. Recompilation emits the same 85-check `Research.lean` bytes as the
preserved final candidate. None of these software checks proves RH or universal
compiler correctness.

One audit-parser defect was found during packaging: apostrophes in Lean names
were not captured by the original regular expression. The affected Lean audit
compiled successfully. The parser was corrected, untouched logs were reconciled
against every declaration marker, and the original diagnostic was retained.
No mathematical source or axiom policy was changed by this correction. The
large legacy complete audit was also changed to a shared traversal of the
official collector, preserving its full constant inventory and the same
permitted axiom union. Its original 739 named reports remain separate.

The first secret scan found six generic API-key false positives in five
historical JSON exports: file SHA-256 values keyed by filenames containing
“API.” Independent review matched every value to the actual referenced file.
The export now labels those six values explicitly as file-digest objects,
retaining readable paths and hashes. Original and exported hashes plus exact
reconstruction preserve the frozen source evidence. This documented metadata
representation exception supersedes the initial all-bytes-identical export
plan for those five JSON files only; the scanner policy and mathematical
sources are unchanged.

Dependency caches, project objects, local staging, runtime process state,
credentials, chats, uncited probes, redundant copies and unrelated projects
are excluded. Original proof bytes and historical evidence remain immutable.
