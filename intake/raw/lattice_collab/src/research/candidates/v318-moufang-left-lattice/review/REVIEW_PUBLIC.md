# V318 independent review (public copy)
Public copy of the two Codex independent-review reports (kept local). The only change is that 2 distinct run identifiers (3 occurrences) are redacted: one rh_collab grant id and one reservation token. Nothing else is altered.

---

## Source and statement review: `REVIEW_V318_SOURCE_STATEMENTS_V1.md` (SHA256 `340d8943e20a55a2b433371567be4e1aa8eb012226a7123fab32c04807a96f99`, kept local)

# V318 independent source and statement review V1

Verdict: PASS at the frozen S1–S5 structural source/statement scope. Fresh kernel rebuild and final independent Lean verdict are pending. Reviewer: /root/v318_independent_review, Codex session 01a18975-991e-7943-af13-3845a7477801; non-author. Claude remains lead. No candidate or supplier source was edited.

## Reviewed identity

Candidate: `.rh-worktrees/lattice-collab/research/candidates/v318-moufang-left-lattice`.

- FREEZE.json: `23008d9bb16c35e2f21b302ddd48752011a107e65a517a72cedf9873d61b94e7`.
- freeze_notes.json: `0ee54b47563a936f1d200e2800f8a21532a218f66d5a45f7ed10b10b9ad462ab`.
- CHECK_PINS.json: `060bc5d237a541092ae5e8ce51db19616ae28fd8d1414446422cf5cebae52834`.
- check.py: `6d61d752be4a1f92000474f48b727199222a7c12cae8f1e30385925c6f667251`.
- V318Ring.lean: `8b447beb61c4aea73b3dae3c56fca4437418b45203a10dafef6bc39389fcaec2`.
- V318Native.lean: `2f22e4013080da1f7564e2c3920e10187cb823335410f49ae6da50bcf3ee5f33`.
- V318Audit.lean: `174ada5799aee522cd53c841bf93b8a755ff59a9f6bacbcbf2e05f6993e3b6d0`.
- Lead scope V318_MOUFANG_LEFT_LATTICE_SCOPE_V1.md: `02a3c540bf9774b974b8732726a4b5295c1e8487ee04c3bd443509528d0a0a51`.

Independently recomputed all 25 freeze members, the scope pin and 13 supplier pins: zero mismatches. All 13 suppliers also match their committed HEAD bytes. Read the complete two proof modules, exact scope, audit source and checker, plus the substantive definition/bridge anchors below. Canonical recovery passed 115 manifests / 9,379 unchanged files. No broad historical re-audit was needed.

## Intended objects and hypotheses

`ClockAlgebra.lean:9,29,33` supplies the actual weighted eight-coordinate `star`, `normSq`, `octConj`. This is octavian multiplication, not `fieldMul`. `TauThreeDigits.lean:58` defines the reused `V231.assoc a b c = (a⋆b)⋆c − a⋆(b⋆c)`. The candidate introduces no replacement definition.

The native lattice is the original coefficient `VecZ` under `latticeVec` (OctavianLattice:11), physical scaling `physicalVec k = (1/12) • castZ k` (PhysicalLifts:7), and product from the original integer structure table `octC` (LatticeClosure:53). `conjCoefficients` is the actual basis-coordinate conjugation, including coordinate six `−c6−c0` (OctavianLattice:159), not naive sign reversal of coefficient entries. `latticeN_eval` (LatticeIntegral:100) identifies native norm with physical norm. V228 `phys_injective` (:513) and `octConj_phys` (:554), together with `physical_latticeProduct` (:56), supply exactly the bridges used by S4.

All ring laws quantify over every CommRing and every eight-coordinate input. No positivity, nonzero, primality or norm-one premise has been inserted into those laws. The native inclusions quantify over every c and x/y, with exactly `latticeN v = 1`. Zero c, x and y are retained. There is no unproved supplier inside this unit.

## Statement and proof route

1. S1 `left_moufang`: `z⋆(x⋆(z⋆y)) = ((z⋆x)⋆z)⋆y`. The defect is the sum `[z⋆x,z,y]+[z,x,z⋆y]`; V231 `assoc_mul_first_mid'`, `assoc_mul_left_right`, `assoc_swap12`, `assoc_cyclic` and negation cancel it. The used identities were read at their exact source statements.
2. S2 `lambda_formula`: `N(v) • (v̄⋆(q⋆c)) = ((v̄⋆q)⋆v̄)⋆(v⋆c)`. S1 and `star_octConj_left` preserve both parenthesizations and the norm factor.
3. S3 `defect_split`: `v̄⋆(q⋆c) − (v̄⋆q)⋆c = V231.assoc v q c`. Eight coordinate lemmas unfold the actual definitions and use `ring`; no external certificate is a premise.
4. S4 `left_incl_witness`, `right_incl_witness`, `left_lattice_incl_a`, `left_lattice_incl_b`: native left multiples `L_c = {y⋆c | y : VecZ}` are retained. The witnesses are exactly `y=(v⋆x)⋆v` and `x=(v̄⋆y)⋆v̄`. Physical injectivity reduces each native equation to the ring law, and `latticeN v=1` removes its norm factor. `left_lattice_range_eq` proves the corresponding `Set.range` equality from both existential inclusions. It neither assumes nor replaces an inclusion.
5. S5 `dLaw_record`: `(((v̄⋆q)⋆v̄)⋆v)⋆c = N(v) • ((v̄⋆q)⋆c)`. V228 right cancellation, conjugation involution and `star_smul_left` prove the exact ordered statement.

The added `moufang_left_incl` is the explicit all-ring law needed for S4(a). The audit examples check all scoped types, both explicit witnesses and the range equality. Namespace-local `ext8` and `star_octConj_star_right` duplicate V317 helper functionality; this is harmless reuse of elementary infrastructure, not a new mathematical claim and not a reason to alter frozen sources. V317 is not imported.

## Validation design and limits

The frozen checker requires the CLI SHA of CHECK_PINS and checks the native Lean binary, version, locked package revisions, scope, all supplier source hashes and exact imports. The intended rebuild compiles the complete 13-module project supplier closure and all three candidate modules into an isolated fresh directory. LEAN_PATH contains only fresh project objects and locked package caches. No network, native_decide, proof-limit change or unproved custom axiom is introduced.

The audit inventories owned declarations by defining module, not namespace or a manually selected theorem list. Thus generated simp constants are included. It calls Lean.collectAxioms on each inventoried constant and each direct supplier. The checker requires one parsed transitive axiom record per owned constant and coverage of all ten endpoints; only propext, Classical.choice and Quot.sound are permitted. The author counts (26 owned, 252 direct records) remain evidence to reproduce, not this report's kernel verdict.

This source PASS is structural only. It proves neither a canonical transport nor the R16-L existence/isometry/tie/record-family claims beyond these identities. It supplies no history map, coefficient identity, weight coupling, sign, bound, V305 OneSidedProjectedTwoWidthBound or RH implication. The three RH obligations remain distinct and open.

Next action: execute the exact packet's managed checker under grant [REDACTED-RUN-ID], 24 GB, no GPU, 16 declared scheduling threads (not a hard Lean thread cap), preserving 1800 seconds per module and ten-second heartbeats; inspect fresh output and publish a separate final rebuild verdict.

---

## Independent rebuild review: `REVIEW_V318_INDEPENDENT_REBUILD_V1.md` (SHA256 `0f2be67428313d0cae733224bdc54e0831deb2c0d02de81f6f8852c79002e1da`, kept local)

**PASS — independent intended-object Lean review of frozen V318 S1–S5, at structural scope. No correction required.** Reviewer `/root/v318_independent_review` is independent of the Claude author. Source semantics, a fresh rebuild of the complete project import closure, and transitive axioms have been reviewed. Canonical acceptance and integration remain lead-owned; this review moves no RH node.

The immutable [source review](/Volumes/data/Projects/motu/lattice-graph/research/collab-lanes/round13-L1-codex-genome/REVIEW_V318_SOURCE_STATEMENTS_V1.md), SHA256 `340d8943e20a55a2b433371567be4e1aa8eb012226a7123fab32c04807a96f99`, records the exact declarations, quantifiers, native witnesses and substantive suppliers. That source-only report is unchanged; this new report supplies its pending independent kernel evidence. Reviewed FREEZE.json remains `23008d9bb16c35e2f21b302ddd48752011a107e65a517a72cedf9873d61b94e7`; scope remains `02a3c540bf9774b974b8732726a4b5295c1e8487ee04c3bd443509528d0a0a51`; CHECK_PINS.json remains `060bc5d237a541092ae5e8ce51db19616ae28fd8d1414446422cf5cebae52834`.

The independent run compiled thirteen supplier modules, `V318Ring`, `V318Native`, and `V318Audit` into the isolated granted directory. **All sixteen compiler returns were zero. All sixteen fresh object hashes and all sixteen fresh log hashes equal the author's corresponding bytes.** Every recorded source/object/log/stdout/stderr hash was checked against the actual file and against author evidence. Both mathematical-module logs, all compiler stderr files, and managed stderr are empty. All 25 frozen members, the scope and thirteen supplier source identities remain unchanged. The suppliers matched committed HEAD at preflight. No frozen source was repaired or refactored.

Independent audit parsing gives **26 owned constants: 17 Ring and 9 Native**, comprising 22 explicit theorem declarations and four generated simp constants. The defining-module inventory includes each generated constant; exactly one transitive-axiom record covers every owned constant. All ten named endpoints are present. All **252 distinct direct suppliers** have matching axiom records and belong to the pinned project closure or permitted library modules. The axiom union is exactly `propext`, `Classical.choice`, `Quot.sound`. Both parsed JSON outputs match the actual audit log. Typed examples for S1–S5, both explicit witnesses and the `Set.range` equality were rebuilt. Audit examples are not miscounted as owned proof-module declarations.

The intended objects are unchanged `DesertOctavian.star`, weighted `normSq`, `octConj`, committed `V231.assoc`, and native `latticeProduct`, `conjCoefficients`, `latticeN`. S1, S2, S3, S5 and the inclusion helper hold over every `CommRing`, with literal factor order and parentheses. S4 quantifies over all native c and x/y under exactly `latticeN v = 1`; it uses the actual physical k/12 bridge and injectivity. Its witnesses remain `y=(v x)v` and `x=(v̄ y)v̄`. The resulting range equality is precisely the native left-multiple identity `L_(vc) = v̄ L_c`. There is no hidden estimate, nonzero-input restriction or alternate multiplication.

Toolchain: `Lean (version 4.28.0, arm64-apple-darwin24.6.0, commit 7e01a1bf5c70fc6167d49c345d3bf80596e9a79b, Release)`; executable SHA256 `2974847fff2e2621502841f4c2dbac4035b4847d6060a4f2087cbc0d04005e37`; Mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All locked package revisions, lock/checker/parser hashes and fresh-object LEAN_PATH were reconciled. The checker requires and records the exact external CHECK_PINS SHA. The actual compiler commands retain default proof limits; no native proof shortcut or custom unproved axiom appears in the validated chain.

The exact managed launch is recorded in [LAUNCH_ELEVATED_01.json](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v318-moufang-left-lattice/codex-review01/LAUNCH_ELEVATED_01.json). It used task `v318-codex-review`, host `codex`, session `01a18975-991e-7943-af13-3845a7477801`, grant `[REDACTED-RUN-ID]`, 24 GB, no GPU, and 16 declared scheduling threads (not an enforced Lean thread cap). The frozen checker runs sequential modules, no `-j`, at most ten seconds between compiler heartbeats, and 1800 seconds per module; no total timeout was added.

The initial sandbox attempt was refused before reservation or Lean launch because `/bin/ps` was denied. Its exact argv and original logs are preserved. Root then launched the same approved command with corrected execution permission; this was not a mathematical retry. Root exec session 43332 ended rc0. Reservation `[REDACTED-RUN-ID]` used supervisor 9689 and checker 9696 (the outer root launcher recorded PID 9679). Checker time: 2026-11-14T06:45:25.247078+00:00 to 2026-11-14T06:48:26.076391+00:00. Managed finish: 06:48:27 UTC, elapsed 182.477 seconds. Managed sampled peak footprint was 9,265,757,032 bytes; compiler child peak RSS was 13,936,754,688 bytes. These are distinct measurements, both below the declared memory budget.

Terminal status and exact-token reservation history were inspected and saved: `available=true`, `claim=null`, `kernel_lock_held=false`, `legacy_lock=null`, finished rc0. No V318 build remains live. No reservation or unrelated lock was cleared manually.

The helper duplication with V317 (`ext8`, conjugate-right cancellation) is harmless namespace-local infrastructure; it was not presented as a new discovery or repaired in the frozen unit. The scope is structural S1–S5 plus the direct inclusion/range corollaries. This unit does not certify the broader R16-L native isometry/existence/tie/record transport package, a canonical choice, or record-family multiplicities. It supplies no history map, coefficient identity, weight coupling, sign, bound, V305 `OneSidedProjectedTwoWidthBound`, or RH implication. Those obligations remain separate and open.

| Evidence | SHA256 |
|---|---|
| [REVIEW_VALIDATION.json](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v318-moufang-left-lattice/codex-review01/REVIEW_VALIDATION.json) | `aee30c0e19e3329919ee4d21f5d73a70b410d8b273521ba0230fc41ea62ed55c` |
| [BUILD_RESULT.json](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v318-moufang-left-lattice/codex-review01/BUILD_RESULT.json) | `3120804c12f4550cd71c9259da3cd82dbd75f9f5fc1c3db1666be8a329533756` |
| [AXIOM_AUDIT.json](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v318-moufang-left-lattice/codex-review01/AXIOM_AUDIT.json) | `6c7275204531ae6ed20a3bc11075cfbdf4a52c0e6435e9399cf317af2c97d0a2` |
| [V318Audit.log](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v318-moufang-left-lattice/codex-review01/V318Audit.log) | `9ccec5994b830af61cb6e4218f52433ed5201a8035e143aeecd1c854f54924b0` |
| [LAUNCH_ELEVATED_01.json](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v318-moufang-left-lattice/codex-review01/LAUNCH_ELEVATED_01.json) | `bca735b1984fb6a09a70ad7f37d84638ef3c4b811fb22786428fa1900d31b684` |
| [RH_COLLAB_RUN_ELEVATED_01_STDOUT.log](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v318-moufang-left-lattice/codex-review01/RH_COLLAB_RUN_ELEVATED_01_STDOUT.log) | `81762e11b550930b93ec8fd6bcf375972de89545f76b10a7cf3be8bdaa76a682` |
| [TERMINAL_STATUS.json](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v318-moufang-left-lattice/codex-review01/TERMINAL_STATUS.json) | `3dd1806b4bca45202ecbe36f737dc2cc8e6bfb08df85e8debfdebcf3bec65122` |
| [SANDBOX_ATTEMPT.json](/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v318-moufang-left-lattice/codex-review01/SANDBOX_ATTEMPT.json) | `e0a88a4b3cfaa844a846bff08aee9b58a14a5348134d5d1eae1ce7b874ca1bc7` |

The validation JSON retains all sixteen exact source/object/log triples, the complete owned and direct-supplier inventories, endpoint axioms, reservation receipts and 282 reconciliation checks. Only the assigned isolated review-build directory and new L1 reports were written. The coordinator/root update the small task packet and continuity state; the lead owns canonical integration. Report created 2026-11-14T06:50:57.766630+00:00.
