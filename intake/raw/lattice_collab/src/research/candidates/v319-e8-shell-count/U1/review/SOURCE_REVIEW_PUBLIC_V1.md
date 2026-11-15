> Public derivative V1 of the frozen source-stage review. The original remains local,
> SHA-256 `d524a1b0fc4a15464a6de5c772015945b1213700ac3f8e9abe9c81db152b7bd2`.
> Only the single delegate-grant identifier has been replaced by `[REDACTED-GRANT-ID]`;
> this provenance note is added. The historical fresh-build-pending verdict below
> is superseded by the unchanged `REVIEW_FRESH_CODEX_V1.md` in this directory.

# V319 U1 Codex independent review — source stage

Date: 2026-11-14. Reviewer: `/root/v319_u1_source_review`, Codex session
`01a18975-991e-7943-af13-3845a7477801`; not the proof author.

**SOURCE PASS at the stated structural scope. Retained evidence validation PASS.
Fresh Codex rebuild PENDING. This report is not final Lean release approval.**

This stage performed only source inspection and small read-only hash/provenance
checks before saving this report. It launched no Lean build, Docker container,
experiment, or new recovery audit. The coordinator's successful unchanged
recovery from this session, **115 manifests / 9,379 files, receipt `3f001b39`**, is
reused. The original corpus and frozen candidate were not edited.

Saving this file was separately authorized by root under the existing isolated
L1 grant. Immediately before creation, `rh_collab.py check-write` returned exit
0, driver revision **7**, delegate grant
`[REDACTED-GRANT-ID]`, for this exact path and session. This write
does not acquire the driver role or authorize computation.

## Exact scope

Candidate directory, relative to `/Volumes/data/Projects/motu/`:
`.rh-worktrees/lattice-collab/research/candidates/v319-e8-shell-count/U1/`.
The sole import in `V319Frame.lean` is `ShellFrame`. The namespace is
`DesertOctavian.V319`; there are no ambient variables, instance hypotheses,
structure fields, or open mathematical suppliers in its four public declarations:

```lean
def E8Frame (D : VecZ) : Prop :=
  (∀ i, D i % 2 = D 0 % 2) ∧ (∑ i, D i) % 4 = 0

theorem frameAdmissible_iff_E8Frame (D : VecZ) :
    V171.FrameAdmissible D ↔ E8Frame D

theorem shell_card_eq_frame_ncard (n : ℕ) :
    (shell n).card =
      Set.ncard {D : VecZ | E8Frame D ∧ ∑ i, D i ^ 2 = 8 * (n : ℤ)}

theorem shell_card_zero : (shell 0).card = 1
```

These are the intended U1 statements, including every natural norm level and
zero. No positive-norm, primitivity, prime-power, parity-subset, or quotient
restriction has replaced the complete shell. U1 does **not** evaluate the frame
count: `shell_card_eq_240_sigma3`, the theta/modular-form units, any V305
arithmetic supplier, and RH are outside this result.

## Source and freeze identities

All hashes below were recomputed from the current bytes during this source
stage. Paths beginning `U1/` or `U1-review/` are relative to the candidate's
parent directory `research/candidates/v319-e8-shell-count/` in the worktree.

| File | SHA-256 |
|---|---|
| `U1/V319Frame.lean` | `f752f25f1f8842bde9ced92e44ab52f919bbfbd4d79a54a221b9b1ac8383ed6c` |
| `U1/FREEZE.json` | `45dcfe31c23af44917e0e1f822005627655e5b50b4e429a9be51f6a29b5d1b95` |
| `U1/V319Audit.lean` | `2b7f565008c1fd0914e0785dd6b73d402c12905e87a01f9d968b21c5f8f6604b` |
| `U1/check.py` | `7a887a6181805397dc10b30cec2798412f081dcd85493a753372536b78a916fb` |
| `U1/CHECK_PINS.json` | `0a157f5fc1a73ca3112ac256de3c041c85ee297d16e45073eee1a7ca672eb225` |
| `U1/freeze.py` | `a6c84f26687f9ff5c236a64a8688cab896e8444c405765c1c20cf8733441ecab` |
| `U1/freeze_notes.json` | `42551d772b60b7c4c7d53b6cc1f4c2098cfddafafbcd1c90680d5a269fc3c912` |
| `SCOPE.md` | `71cb9452eaac17b55322a643fa3bf144524a7018ef7331f902b4ae946e39e4d9` |
| `U1-review/REVIEW.md` | `ad0a6df388244cd57e0e4d8cc03be75e5910fbac07e011a3c765b67231934f51` |

All **6** `FREEZE.sources` and **9** `FREEZE.evidence_files` members match their
recorded hashes. All **32** `CHECK_PINS.json` source/infrastructure members match:
27 project suppliers, SCOPE.md, build inventory, Lake manifest, builder and axiom
parser. The exact supplier digests are preserved in the hash-identified
`CHECK_PINS.json` rather than duplicated into a new mutable pin list.

## Intended-object and mathematical inspection

The substantive definitions were read directly from pinned `formal/modern/`
sources, independently of SCOPE.md and the prior review narrative:

- `OctavianTypes.lean:5`: `VecZ := Fin 8 → ℤ`.
- `OriginalOctavians24.lean:58,75`: the actual `Generations.octB` basis and
  positive weighted norm `normZ`, with coefficients `1,2,3,6,1,2,3,6`.
  This supplier has SHA-256
  `65db7bd884837aad5b502ec7e060af4d9cf5611cdc8e2d19edbe66cb329e8458`.
- `OctavianLattice.lean:11,21,61,71`: `latticeVec`, `IsOctavian`, finite `shell`,
  and `mem_shell`. The membership theorem is exactly
  `IsOctavian k ∧ normZ k = 144 * n`; the finite coordinate box omits no member.
- `PhysicalLifts.lean:7,9` and `LatticeIntegral.lean:100`: physical `k/12`,
  `normSq (physicalVec k) = normZ k / 144`, and
  `normSq (physicalVec (latticeVec c)) = latticeN c` preserve the normalization
  `normZ (latticeVec c) = 144 * latticeN c`.
- `ProfileCongruence.lean:12`: `latticeVec_mem_shell_iff` connects the complete
  original shell to `latticeN c = n`, with no cache or extra premise.
- `IntegerFrame.lean:10,20,132,143`: the literal integer frame, its exact
  `∑ D_i² = 8 * latticeN c` identity, axis coefficients, and reconstruction.
- `FrameImage.lean:9,13,17,49,66`: the actual numerator, divisibility predicate
  `∀ t, 4 ∣ frameNumerator D t`, inverse and both reconstruction directions.
- `NaturalReturn.lean:124`: `ShellIndex n := {k // k ∈ shell n}`.
- `ShellFrame.lean:30,43,46,57`: coefficient/shell equivalence, unchanged frame
  level, coefficient/frame equivalence and their composite `shellFrameEquiv`.

The first U1 theorem expands all eight original reconstruction divisibilities
and proves both directions using integer arithmetic (`omega`). Common parity
and sum divisible by four describe twice the usual E8 coordinates: for `D=2x`,
the coordinates of x are all integral or all half-integral and their sum is an
even integer. The level `∑ D_i²=8n` therefore uses `∑ x_i²/2=n`; no factor of two
or physical scale has been lost.

The count theorem composes the actual `ShellIndex n ≃ V171.FrameShell n` with
the pointwise predicate equivalence, then uses `Nat.card` congruence and
`Nat.card_coe_set_eq`. This keeps all signs, coordinate order and multiplicity.
The zero-shell theorem directly proves the singleton: `normZ k=0` and
`coordinate_sq_le_normZ` force each coordinate to vanish, while `latticeVec 0=0`
supplies the zero vector's lattice membership.

No hidden estimate, shell-growth formula, theta series, external calculation,
or classification theorem is a proof premise. `Set.ncard` is the stated
cardinality interface. Its explicit finite-fiber packaging for later analytic
regrouping belongs to U7; this is not a defect in the U1 count identity and
should not be silently promoted to an already exported finiteness theorem.

## Imports and retained audit coverage

An independent traversal of the actual project `import` lines from `ShellFrame`
found exactly the following **27** modules, equal to the pin set. The only
external import reached was `Mathlib`:

```text
OriginalOctavians24  OctavianTypes       ClockAlgebra
MetricCoordinates   ClockGeometry       OctavianLattice
PhysicalLifts       LatticeIntegral     IntegerFrame
FrameImage          SphereMeasure       MixedProfile
LatticeClosure      CollisionCounting   CollisionNormalization
SphereCollisions    DenominatorBridge   SandwichPairing
OuterFactor         LocalCongruence     ProfileCongruence
ClockNonvanishing   NaturalReturn       UnitCompensation
HistoryMaps         SignedCoefficient  ShellFrame
```

`V319Audit.lean` elaborates the literal frame predicate, original shell
membership, and all three intended theorem signatures, then names the four
public declarations in `#print axioms`. The retained generated
`PublicationAudit.lean` enumerates constants by their defining module and calls
`Lean.collectAxioms` for each; it does not rely on source regex enumeration.
The retained complete inventory contains **21 constants**: four public
declarations, `E8Frame._proof_1`, and sixteen arithmetic auxiliary proofs.
The complete and named reports have only
`{propext, Classical.choice, Quot.sound}` in their transitive union. All four
public endpoints report that permitted set. These are saved machine outputs
whose provenance and hashes were checked here, not a fresh Codex execution.

The prior independent review's compiled exact-type and constant-safety checks
were inspected as corroborating evidence. They are not substitutes for this
reviewer's direct source inspection. No source correction is requested.

## Retained build provenance checked

The retained author build is `U1/evidence/BUILD_RESULT.json`, SHA-256
`cb49fd9762eb138844c918078ea54e71d4875553290f953bdf327278381bb6f0`.
The audit JSON is `U1/evidence/AXIOM_AUDIT.json`, SHA-256
`a1dbae5c4ba0e9749fe706cb3abf98ea5d19555885c6f26e628d21a615a01e4b`.

It records release mode PASS, 2026-11-14 13:54:18Z–13:56:03Z, with all 27
suppliers rebuilt, exit 0 and zero warnings. `V319Frame`, `V319Audit`, and the
generated complete audit also exited 0 with zero warnings/errors. Every
recorded source, log and object was located at the retained workspace and
rehash-checked against this build result; no mismatch was found.

The retained `V319Frame.olean` digest is
`1e0609bf9d52e6e05f991a812fb722b7e816bf01b39e5dfd2c18e295dd83c3f3`;
`V319Audit.olean` is
`6edddd51cc6f8b950b5b3325883bfbab862ecc5c7c39ee3ec04f0b63d4924b2e`.

The pinned Docker image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
Lean is **4.28.0**, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`;
Mathlib is `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The checker validates
all nine locked package revisions and clean package source trees. It compiles
with the ordinary Lean CLI and no raised proof-limit flags.

`check.py` was read in full. Its release mode requires a fresh directory under
`.build/v319-u1/`, rebuilds every project supplier, snapshots the owned sources,
and uses only that fresh object directory plus pinned package paths. It invokes
the pinned builder's generated complete-constant audit, requires one transitive
record per enumerated constant, requires every public endpoint, and rejects
nonpermitted axioms. It is adequate for a separately admitted replay without
editing the frozen checker.

The author's invocation omitted the protocol-required
`--external-cleanup-required`; this is a lifecycle deviation, not a hidden Lean
premise. Its retained Docker record says the named container was absent after
exit. A new Codex run must use the flag and satisfy independent cleanup checks.

## Proposed fresh replay — pending separate admission

No workspace was created and no command below was run in this review stage.
The proposed fresh directory was confirmed absent during source inspection:
`/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v319-u1/codex-review-v1`.
Root must recheck authority, availability and aggregate resource headroom, then
authorize/create this exact output directory before launching. This report's
L1 write grant supplies no authority for that build directory.

Proposed payload, from `/Volumes/data/Projects/motu/`, subject to a separate
deadline/cleanup controller and root admission:

```sh
python3 -B tools/rh_collab/rh_collab.py run \
  --host codex --session 01a18975-991e-7943-af13-3845a7477801 \
  --task v319-u1-codex-review \
  --workspace /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v319-u1/codex-review-v1 \
  --memory-gb 36 --threads 8 --external-cleanup-required \
  -- python3 -B /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v319-e8-shell-count/U1/check.py \
  --mode release \
  --output /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v319-u1/codex-review-v1 \
  --jobs 8 --memory-gb 32
```

Proposed resource envelope: 36 decimal GB for the entire reserved family,
including Docker's `32g` (32 GiB) cgroup limit and host overhead; eight CPU
threads, no GPU. Establish combined machine usage below the project's 90 GB
ceiling before launch. No retry, resource enlargement or proof-limit change is
authorized by this recommendation.

**The frozen checker has no overall timeout.** A separately admitted controller
must enforce a 600-second deadline, deliver TERM, allow at most 15 seconds of
grace, then stop the exact named container and remaining job family if needed.
Its container identity is `v319-u1-` plus the first 16 characters of the actual
reservation token. The checker has TERM/INT and finalization handlers which
attempt `docker kill`, but those handlers are not an independent deadline or
machine-wide resource certificate. Before exact-token recovery, independently
verify that exact container is absent, no associated workers remain, and
resources have drained. The external-cleanup flag intentionally retains the
reservation barriers until that verification.

After a successful fresh replay, inspect the new source/object/log hashes,
21-constant audit coverage and permitted axioms against these pins. A separate
recorded acceptance decision is still required. Root owns integration and the
coordinator owns continuity; this report promotes no canonical proof node.
