# V298 publication projection: delta review

**Verdict: PROJECTION PASS (items 1–4 and 6) with ONE CORRECTION REQUIRED before staging (item 5).**
- The portable metadata projection preserves every piece of verified evidence exactly.
- It upgrades no status and makes no claim of RH, of a proved H or of acceptance.
- Item 5 fails: a token-bearing private wrapper log sits inside PUB. See DEFECT D1.

This is not acceptance and not publication.

## Provenance
- **Reviewer.** A fresh nonauthor Claude `rh:reviewer` (parent session a3ae392c-6f20-483a-90bf-fe50c31b6c1b). It did not author the candidate or `prepare_publication.py`; it authored the independent harness and the final review 5bb9883f.
- **Method.** Read-only. I used only `python3 -I -B -c` reads, re-parses and sha256 hashes, plus `git check-ignore`/`git status` reads. There was no build, no Lean and no runtime.
- **Not reread.** I did not reread the math sources. Theorem types were compared against the kernel-printed surface recorded in AUTHOR_AUDIT.
- **Tokens.** No token value was printed or copied.

## Hashes checked (sha256, recomputed)
R = `/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1`; PUB = `R/publication`; RR = `R/review`.

**Projection files**

| file | sha256 |
|---|---|
| PUB/FREEZE.json | b4f61faff31a4e03fb63cf4d5b6ff44b38eac7bf89e0b00fc59fcf8f3fa803bf |
| PUB/AUTHOR_BUILD.json | ba1035de3d27f0d8e606b8624d15ca6d1caf699a4f898ee99aba32d6e8722f6c |
| PUB/REVIEW_VALIDATION.json | facf6755c2742ac86350604c471d4757e06a8deffcbb7568df1e6e1df7fee242 |
| PUB/PROJECTION_RECEIPT.json | 97a18a8e75c9d2f6391f2a9cd77124d012d58aad3732e3a5702b928559aa6c34 |
| PUB/RELEASE_PROPOSAL.json | 14f1c4823856a0c21c9588f12fb5deae7bfce99299bddb526ea29785ff045c80 |
| PUB/ROOT_ACCEPTANCE_PROPOSAL.json | 912e4d4d2e0142c90aaabe16a5a28e974581d733b3a9bd7ae2da6445eb0d0f2c |
| PUB/ROOT_PROJECTION_ADMISSION.json | 41a4781d365f8149c4c4c76135546ad14d6b9248f8717c05571a006c4c5d3a70 |
| PUB/SCOPE.md | 4e20f49dbc41386239a652d16bda241c379fa3b9d3fd24e393ac285380bd2ebc |
| PUB/REPRODUCE.md | 00d6409ae70831df9ab5aca984df0802f295af696c5e27073afb50d2c90c7a42 |
| PUB/README.md | 6b49d50b116a9e3d921ec4ccf4c0e67cc0be72c5196fb8b09346bd9878478911 |
| PUB/SOURCE_REVIEW.md | 46bfdc13a6abc2463435e1ce17c53cb37785c986bb9f9a8923e16018ac55e283 (byte-identical to my source review) |
| PUB/METADATA_SOURCE_REVIEW.md | cb14927b08585410a4c9d01c4aa4b84a53894d166f6ad7d00e11380a03d954eb |
| PUB/prepare_publication.py | 6e6bd43b5f11a0e4f6a89f076544fa6db6c7f830eea7c20d6718692837b8a51a |

**Final review and its evidence**

| file | sha256 |
|---|---|
| RR/REVIEW.md | 5bb9883fc5906c872ccd75b59e3ad20404ded1a68406a741dba970c693d00fd5 (my final review, captured exactly) |
| RR/evidence/VALIDATION.json | 55670d8e62578863744f0a5a92c5aa91f7b3a412ad1cedd2cf95b8f181dc9b6c |
| RR/evidence/RECEIPT.json | 76d3231d2bbd6101df80c12ed0c2a09aa597398d13eec753739b6116ea9a8a92 |

VALIDATION has status PASS, review 5bb9883f, rebuild c0f7ff20 and the counts of the independent build. RECEIPT has status PASS_AT_STATED_SCOPE, review 5bb9883f and validation 55670d8e.

**Verified evidence the projection was compared against:**
- c9b39f79 (AUTHOR_AUDIT)
- d6e08f87 (author BUILD_RECORDS)
- fc04863a (AUTHOR_FREEZE)
- c0f7ff20 (INDEPENDENT_BUILD)
- cbb043d2 (fresh BUILD_RECORDS)
- b4cb1d26 (ExpectedAudit.log)
- 75aacfc9 (raw ProjectedAudit.log)
- 1f14f944 (derived `evidence/lean-full-check.log`)

## Checks
1. **Records, axioms, counts: PASS.**
   - `AUTHOR_BUILD.declarations` and `REVIEW_VALIDATION.declarations` (823) equal the ordered author owned-record names.
   - `complete_constant_axioms` (823) in both files equals AUTHOR_AUDIT `axiom_records` and INDEPENDENT_BUILD `axiom_records`, with order and content intact.
   - `defining_module_records` equals the owned records, and `owned_constant_counts` equals `counts_by_module`.
   - The raw ProjectedAudit re-parse and the fresh ExpectedAudit candidate-block re-parse both equal AUTHOR_AUDIT, including all 1635 direct constants.
   - Counts are preserved. Author: 823/823/1635/307/38. Review: 823/823/1635/307, 51 harness, 316 union, 40 fresh.
2. **Audit alias and raw-to-derived identity: PASS.**
   - In AUTHOR_BUILD, the ProjectedAudit target appears as `Audit`. Its `raw_log_sha256` is 75aacfc9, equal to the author record, and its `log` is the derived compatibility log 1f14f944. It is flagged `derived_not_kernel_stdout`.
   - Recomputing the frozen parser's `normalize(owned, axioms, 75aacfc9, c9b39f79)` reproduces 1f14f944 byte-for-byte, so the derived log is a deterministic bijective projection of the raw audit.
   - Both raw audits are retained in FREEZE `files`: R/run/ProjectedAudit.log, RR/run/ProjectedAudit.log and RR/run/ExpectedAudit.log.
   - For the other 37 targets, the source, object, log, exit-code, dependency-object, command and cwd fields equal the author's `BUILD_RECORDS` exactly.
3. **Frozen evidence and scope: PASS.**
   - The scope string equals the plan's `author_scope` exactly in FREEZE, AUTHOR_BUILD, REVIEW_VALIDATION, RELEASE_PROPOSAL and ROOT_ACCEPTANCE_PROPOSAL.
   - Statuses: FREEZE is `portable_evidence_projection` with `no_acceptance_claim` set; AUTHOR_BUILD `proof_status` is `lean_candidate`; RELEASE and ROOT_ACCEPTANCE are `DRAFT_NOT_ACCEPTED` (proposed `lean_verified` only); the receipt is `DRAFTS_PREPARED` with `no_acceptance_or_registration`.
   - H is listed as unproved in `not_proved`, `remaining` and `remaining_inputs`.
   - SCOPE.md's displayed `combined_abs_le` and main theorem match the kernel-printed types in AUTHOR_AUDIT: `ProjectedTwoWidthBound → RiemannHypothesis`, with sole hypothesis h.
   - All 155 FREEZE `files` re-hash with no drift. They include both BUILD_RECORDS, both BUILD_CONTEXT, AUTHOR_AUDIT, AUTHOR_FREEZE, INDEPENDENT_BUILD, REVIEW.md and the harness sources.
4. **Omitted objects: PASS (disclosed), with a limitation.**
   - The 78 omitted objects are exactly the 38 author objects plus the 40 fresh reviewer objects. Each carries its path, its sha256 (equal to the corresponding BUILD_RECORDS hash) and a reason.
   - Omission does not weaken the record-level identity checks a reader relies on. Both build-record files are retained and pinned, and the author/independent equality of the 38 object hashes stays checkable from them.
   - Limitation: REPRODUCE.md regenerates fresh objects, but it does not compare them to the 78 disclosed hashes. It states that object bytes can vary by platform. A reader can therefore re-check object identity only on the same platform and toolchain, and only manually. See NOTE N3.
5. **Tokens: CORRECTION REQUIRED (D1).** A key-name scan of all seven PUB JSON files finds no `token` key. However, `PUB/PRIVATE_PROJECTION_WRAPPER_RAW.log` contains a `"token"` field. Separately, `RR/PRIVATE_WRAPPER_RAW.log` contains 37 `"token"` fields. No values were printed.
6. **SCOPE.md / REPRODUCE.md: no overclaim found.**
   - **Command check.** I found no wrong command:
     - pin check, lean-toolchain check and lake-manifest check; the manifest hash e3ce02d3 matches the checkout and AUTHOR_BUILD;
     - fresh temporary objects, LEAN_PATH limited to the fresh objects plus the lock package libraries;
     - `-j1`, stop at the first failure, empty-log requirement except the two audits;
     - harness hashes and dependencies taken from REBUILD_PLAN 3ff00a29.
   - **Stale status wording.** See N1.
   - **Codex correction to my REVIEW NOTE 3.** SCOPE.md states this correctly. It presents `riemannHypothesis_of_projectedTwoWidthBound` as proved (H ⇒ RH), says "H remains open", and says "no … equivalence of H with RH … follows". That is, only RH ⇒ H and the equivalence are not established. My REVIEW 5bb9883f NOTE 3 should be read that way; I have not edited it.

## Scope (unchanged)
At the frozen bytes there are two results:
1. **Unconditional:** |Dtilde x w f + Σ_{q∈Icc 2 Q} Λ(q)·lowerColumn x w q| ≤ 13·C0·(1+log 4x), for real x ≥ 256 and w ∈ {2, 4}.
2. **Conditional (proved):** the literal `ProjectedTwoWidthBound` implies Mathlib `RiemannHypothesis`, with axioms {propext, Classical.choice, Quot.sound} only.

The following are open:
- H itself;
- the signed lower-column law;
- the original TwoWidthBound;
- S and moving-height I;
- RH ⇒ H, and the equivalence of H with RH.

This is not RH and not publication.

## Defects and notes
- **DEFECT D1 (publication hygiene; it blocks staging but does not affect the proof).**
  - Two token-bearing private logs sit in the candidate tree: `PUB/PRIVATE_PROJECTION_WRAPPER_RAW.log` (1 `"token"` field) and `RR/PRIVATE_WRAPPER_RAW.log` (37 `"token"` fields).
  - Neither is git-ignored (`git check-ignore` exit 1), and the whole candidate directory is untracked.
  - They are correctly excluded from the FREEZE and RELEASE `files` lists. Even so, a directory-level `git add` would publish reservation tokens.
  - Fix: move both out of the publishable tree, or ignore them, before staging. Then re-run the key scan.
  - The proof evidence is unaffected; neither file is pinned in the freeze.
- **N1 (stale draft status).**
  - SCOPE.md says "Final independent native reproduction, semantic acceptance and root integration are pending", and also "The final independent surface/audit … must confirm the intended objects before root accepts". REPRODUCE.md's first paragraph says the same. Independent reproduction and review are now complete (5bb9883f, 55670d8e, 76d3231d).
  - This understates rather than overclaims. Root should update it when writing final acceptance, citing those hashes and still not asserting acceptance prematurely.
- **N2 (misfiled entry).** RELEASE_PROPOSAL `remaining` and ROOT_ACCEPTANCE_PROPOSAL `not_proved` contain the line "V200 uniform transfer and the actual-height connection are preserved." That is a preservation statement, not an open or unproved item, and this review did not verify it. Root should move it to a separate field.
- **N3 (optional reader check).** REPRODUCE.md could add an optional step: on darwin-aarch64 with the same Lean binary, compare the fresh `objects/*.olean` hashes with FREEZE `omitted_rebuildable_outputs`. Otherwise the audit reconciliation is described in prose rather than scripted; that is acknowledged in the text.
- **N4 (optional SCOPE wording).** SCOPE.md could state explicitly that H ⇒ RH is proved and that RH ⇒ H is not established. The current text is correct.
