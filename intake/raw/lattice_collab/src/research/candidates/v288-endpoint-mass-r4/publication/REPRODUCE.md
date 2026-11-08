# V288 EndpointMass r4: evidence and reproduction

This file describes the evidence recorded for this release and how to rebuild it
from a clean checkout. It changes nothing frozen. `EndpointMass.lean`,
`EndpointMassAudit.lean`, `check.py`, `README.md`, `BUILD_PLAN.md`, `SHA256SUMS`
and the V287 supplier are byte-identical to the frozen r4 inputs listed in
`FREEZE.json`.

## 1. What was actually run (recorded evidence)

There were two separately admitted native runs on one macOS arm64 host: the
author run and an independent rebuild directed by a non-author reviewer. Their raw
native records hold host runtime reservation state, so this public release does not
publish them. They are kept as local canonical evidence, identified by sha256:
- author run: `ccafface4784b2e7a85ec22247cdc23593f5a4357005cad8e4cc780882df45b4`;
- rebuild: `a8e5b1ecda79fb44da7e34bf98e077769960bddcf8ab0908cf4a6cf4c87f082b`.

The published `evidence/BUILD_RESULT.json` and `review/BUILD_RESULT.json` are
field mappings of those records for `tools/verify_current_proofs.py`. Their
`normalized_from` names the raw record and its sha256. Each one lists the fields its generator added
in `generator_added_fields`.

**Toolchain.** The official Lean 4.28.0 `darwin_aarch64` release ZIP, matching
`lean-toolchain` (`leanprover/lean4:v4.28.0`). The version string records commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`.

**Dependencies.** These are the 9 packages at the revisions in
`lake-manifest.json` (sha256 `e3ce02d3…`), listed as `dependency_git_heads`:
mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq,
batteries and Cli. Their compiled `.olean` files are Mathlib's published
upstream cache for that lock. The project's own hash-checked fetch tooling
downloaded them, and they were not recompiled. No package source was changed.

**Targets.** Three targets were compiled fresh, in order, each with
`lean -j1 -o <objects>/<Module>.olean <source>`. The cwd was the source's
directory, and `LEAN_PATH` was the fresh objects directory followed by each
package's `.lake/build/lib/lean`.
1. `research/candidates/v287-twisted-localization-bound/TwistedLocalizationBound.lean`
2. `research/candidates/v288-endpoint-mass-r4/EndpointMass.lean`, which imports
   `TwistedLocalizationBound`
3. `research/candidates/v288-endpoint-mass-r4/EndpointMassAudit.lean`, which
   imports `EndpointMass`

Results:
- All targets exited 0. The two defining logs are empty.
- `EndpointMassAudit.log` (sha256 `12e61ff4…`) is identical in both runs, and so
  are the three object hashes.
- The audit prints one `V288_DECL <name>` line per constant whose defining module
  is `EndpointMass`, 14 in all, and one transitive `collectAxioms` record for
  each.
- Every record uses only `propext`, `Classical.choice` and `Quot.sound`.

**Checker.** The native checker is `native-v7/check_native.py` (sha256
`fba0a51d…`), which lives in the project research tree and is not part of this
checkout. It loads the frozen r4 `check.py` (sha256 `28cff22f…`) by hash and
applies its source, compile and audit acceptance checks. It also adds the
host-side admission, a resource reservation and a byte-identity check of every
input before and after the run. That admission and reservation (16 GB, 1 thread,
the rh_collab wrapper) are specific to that host. They are not needed to
reproduce the result.

Note: the frozen `check.py` is a Linux/Docker-image checker, and its own
`main()` was not used on this host. Only its acceptance functions ran.

No compiled objects, caches, download receipts or raw native runtime records
are committed with this release.

## 2. Rebuilding from a clean checkout

This is the standard route for the same pinned inputs. It was **not executed**
for this release; the recorded evidence is section 1.

```sh
# At the repository root: Lean 4.28.0 is selected by lean-toolchain (elan).
lake exe cache get        # Mathlib's published oleans for the locked revisions
O=$(mktemp -d)
P=$(for d in .lake/packages/*/.lake/build/lib/lean; do printf '%s:' "$PWD/$d"; done)
export LEAN_PATH="$O:$P"
(cd research/candidates/v287-twisted-localization-bound && \
  lean -j1 -o "$O/TwistedLocalizationBound.olean" TwistedLocalizationBound.lean)
(cd research/candidates/v288-endpoint-mass-r4 && \
  lean -j1 -o "$O/EndpointMass.olean" EndpointMass.lean && \
  lean -j1 -o "$O/EndpointMassAudit.olean" EndpointMassAudit.lean > EndpointMassAudit.repro.log)
```

Expected result:
- every command exits 0 with no output from the first two;
- the 14 `V288_DECL` names and the axiom records in `EndpointMassAudit.repro.log`
  equal `evidence/EndpointMassAudit.log`.

`.olean` bytes may differ on another platform. The audit text is the
platform-independent comparison.

`python3 tools/verify_current_proofs.py` re-checks the recorded release and is
not a kernel build. It checks every pinned hash, the freeze, the author/reviewer
independence, the declaration inventory and complete axiom coverage.
