# V319 U1 independent fresh-build reconciliation

Date: 2026-11-14. Reviewer: `/root/v319_u1_fresh_build_reconciliation`,
Codex session `01a18975-991e-7943-af13-3845a7477801`; not the proof author.

**PASS — fresh proof gate at U1's stated structural scope. No corrections.**
This reconciles the single fresh Codex build with the unchanged independent
source review. Final integration remains root-owned and relies separately on
root's cleanup/release evidence identified below. This report does not itself
promote a canonical claim or independently certify process cleanup.

The frozen semantic review is `REVIEW_V319_U1_CODEX_V1.md`, SHA-256
`d524a1b0fc4a15464a6de5c772015945b1213700ac3f8e9abe9c81db152b7bd2`.
Its unchanged source proof inspection is reused, not repeated. The sole
coordinator `/root/continuity_coordinator` supplied same-turn recovery PASS
115 manifests / 9,379 unchanged files, receipt SHA-256
`1a0f11d2e63f92971a906d61dbc70b4abe9aac9bd512b722e7732f6ea8a5598c`,
at `/var/folders/26/gw8zy_zs3m73kc1lptk5y0kr0000gn/T/rh-v319-v2-continuity-w_7yiih3/receipt.json`.
The receipt hash was checked; no recovery, build, import, Lean command or test
was rerun. Work was bounded to saved evidence reads and read-only hashing.
The exact report path passed `rh_collab.py check-write` immediately before
creation, under lead revision 9; the driver check also passed.

## Evidence identity and freshness

All paths below use these bases under `/Volumes/data/Projects/motu/`:

- **L1:** `lattice-graph/research/collab-lanes/round13-L1-codex-genome/`.
- **Build:** `.rh-worktrees/lattice-collab/.build/v319-u1/codex-bounded-v3/`.
- **U1:** `.rh-worktrees/lattice-collab/research/candidates/v319-e8-shell-count/U1/`.
- **Launch:** L1 `v319-u1-codex-bounded-v3-launch-001/`.
- **Controller:** L1 `v319-bounded-rebuild-v3/run-u1-v3/`.

| Evidence | SHA-256 |
|---|---|
| Launch `LAUNCH_EVIDENCE_MANIFEST_001.json` | `d327ac4dca265debe7babfff311070dcbc9b09cbba5c0030f40035ac7f44fbf8` |
| Launch `LAUNCH_RESULT_001.json` | `07fa9f9f12189157eb90d41077df27f920d31016558897ff43e88c6a7e00a051` |
| Build `BUILD_RESULT.json` | `476d974b2c454c6a37c010c5fcb333733f3156570bfca9b86d0956093228af84` |
| Build `AXIOM_AUDIT.json` | `a1dbae5c4ba0e9749fe706cb3abf98ea5d19555885c6f26e628d21a615a01e4b` |
| Controller `RESULT.json` | `f960b4a3f6bc776a71776631970d3fc2faf1678ebab25bdda66f0f1fc1bd8734` |
| U1 `FREEZE.json` | `45dcfe31c23af44917e0e1f822005627655e5b50b4e429a9be51f6a29b5d1b95` |
| U1 `CHECK_PINS.json` | `0a157f5fc1a73ca3112ac256de3c041c85ee297d16e45073eee1a7ca672eb225` |

Every one of the **375 manifest members** matches its saved SHA-256 and byte
count. All **six frozen sources** and **32 CHECK_PINS members** match current
bytes: 27 project suppliers plus five source/infrastructure pins. The candidate
and audit snapshots match the frozen sources. No mathematical source drift was
found. Existing source-review coverage is therefore reusable.

`BUILD_RESULT.json` records release PASS from
2026-11-14T16:04:04.094126Z to 16:05:55.145626Z. The saved checker stdout
explicitly records **27 modules, zero reused development objects**, followed
by successful owned targets and complete-constant audit. The unchanged checker
requires an otherwise empty release workspace before launch. The recorded
`LEAN_PATH` contains this fresh objects directory and the pinned package
directories, with no prior project-object directory.

All **27 supplier compilations and three target invocations** have exit 0,
zero warnings and zero errors. All **89 source/log/object hash references**
were independently reconciled with existing bytes. There are **29 compiled
objects**, not 30: `PublicationAudit` intentionally elaborates without `-o`;
its fresh source, successful invocation and complete output log are present.
The ordinary Lean commands have no raised proof-limit flags.

`V319Frame.olean` has SHA-256
`1e0609bf9d52e6e05f991a812fb722b7e816bf01b39e5dfd2c18e295dd83c3f3`;
`V319Audit.olean` has SHA-256
`6edddd51cc6f8b950b5b3325883bfbab862ecc5c7c39ee3ec04f0b63d4924b2e`.
Both agree with the retained source-stage evidence, while their fresh
compilation provenance is independently established above.

The recorded toolchain remains Lean **4.28.0**, commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`; Mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All nine recorded package
revisions agree with the frozen evidence. Docker uses pinned image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
network disabled, repository read-only and only the fresh build directory
writable. The launcher/controller records agree: wrapper and checker exit 0,
no retry, external cleanup required, 123.436 seconds launcher elapsed.

## Statements and complete transitive axioms

The fresh, hash-matched `sources/V319Audit.lean` successfully elaborates the
literal E8 predicate, original reconstruction divisibility and original shell
membership `IsOctavian k ∧ Generations.normZ k = 144 * (n : ℤ)`. It checks
these exact public signatures in namespace `DesertOctavian.V319`:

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

There is no extra positivity, primitivity, quotient or conditional supplier in
these declarations. The complete original shell, physical `k/12` scale,
`normZ = 144 * latticeN`, and integer-frame level `Σ D² = 8n` remain intact.
All natural n, including zero, are covered; the zero count is separately 1.

The fresh generated audit selects constants by their actual defining module
and applies `Lean.collectAxioms` to each. The raw log has **21 unique
PUBLICATION_DECL entries and 21 matching transitive records**: four public
declarations, `E8Frame._proof_1` and sixteen arithmetic auxiliary proofs.
The named log covers all four public declarations. Raw declarations and records,
both audit JSONs and the frozen inventory agree exactly. Their union is only
`{propext, Classical.choice, Quot.sound}`; every public declaration reports
that permitted set. No admission or unproved custom axiom appears in the
transitive dependency closure.

U1 identifies the frame cardinality but does not evaluate it. Explicit
finite-fiber packaging needed for later analytic regrouping remains a separate
obligation; this report does not infer it merely from the `Set.ncard` identity
(which by itself is not an exported finiteness theorem). The full
`shell_card_eq_240_sigma3`, later theta/modular-form units, V305 signed control,
original-history identification and RH are outside this PASS. The already
proved actual-height connection is unchanged.

## Separately supplied root lifecycle closure and handoff

Root supplied independent full-container-ID/name/list absence checks and all
65 known host PID/PPID/PGID identity checks, then exact-token recovery. This
reviewer only verified the supplied receipt identities, without repeating or
claiming those process checks:

- Launch `ROOT_CLEANUP_001.json`:
  `c736804840159b24a80ee84ec31572e70f402054404c882d3a7b7ab9d0015260`.
- Launch `ROOT_RELEASE_001.json`:
  `bfa35e8cd4bc348339f1a35d2027bbba33ebb76779298384bd328edec706d913`.

The fresh U1 proof gate has no remaining blocker. Root may integrate the
unchanged source PASS with this fresh-output PASS and its separate lifecycle
closure. Coordinator/root retain task packets, canonical status and release
ownership. No commit, map change, new build or successor authorization was
performed by this review.
