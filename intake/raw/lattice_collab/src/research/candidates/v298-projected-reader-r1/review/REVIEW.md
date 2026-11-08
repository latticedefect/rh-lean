# V298 projected reader: final independent review

**Verdict: PASS AT STATED SCOPE.** The verdict covers two results at the bytes listed below:
1. the unconditional complete projected combined-reader bound;
2. the conditional theorem `riemannHypothesis_of_projectedTwoWidthBound : ProjectedTwoWidthBound → RiemannHypothesis`.

It is supported by:
- the unchanged source review 46bfdc13;
- a fresh independent 40-module rebuild;
- a complete transitive axiom audit.

There is no DEFECT in the proof unit. This is **not** a proof of RH, **not** publication and **not** root acceptance.

## Provenance
- **Reviewer.** A fresh nonauthor Claude `rh:reviewer` (parent session a3ae392c-6f20-483a-90bf-fe50c31b6c1b). It did not author the candidate, and it wrote the harness under review: `rebuild.py`, `ExpectedSurface.lean`, `ExpectedAudit.lean` and `finalize_review.py`.
- **Separate harness review.** The harness had its own nonauthor source review on the Codex side: `R/review/HARNESS_SOURCE_REVIEW.md`, f08335d4…, SOURCE PASS.
- **Who ran what.** The fresh run was executed by the Codex driver session (01a18975-991e-7943-af13-3845a7477801) under rh_collab admission (`ROOT_NATIVE_ADMISSION.json`, 5e46b97f…). For this final review I ran nothing: no Lean, no lake, no runtime. I used only `python3 -I -B -c` reads, re-parses and sha256 hashes of the saved evidence.
- **Not reread.** I did not reread the math sources. No evidence anomaly forced it.
- **Tokens.** No token value was copied or printed. A recursive key scan found no `token` field in INDEPENDENT_BUILD.json, run/BUILD_RECORDS.json or run/BUILD_CONTEXT.json.

## Hashes checked (sha256; recomputed by me)
R = `/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1`; RR = `R/review`.

| file | sha256 |
|---|---|
| RR/evidence/INDEPENDENT_BUILD.json | c0f7ff206f4310471c7b7b67bdf281a6839dfeaafa8176d430b27865ef939501 |
| RR/run/BUILD_RECORDS.json | cbb043d2daf6eb5c964e44c411988743c66c7edd0159b013cfc0b84ab68f81bc |
| RR/run/BUILD_CONTEXT.json | a2eb66c91f853716114d4ac748cf5478e67c99a00994d14deb7653e323a22b62 |
| RR/run/ExpectedAudit.log | b4cb1d26d26d5d58d9db72934bf1392de83026dd90e49b4abedbc358698eed03 |
| RR/run/ExpectedSurface.log | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 (empty) |
| RR/run/ProjectedAudit.log (fresh) | 75aacfc90612952f77e5c1e17f93354d55ad138bdfcdd9be8c40211a85266aa1 (= author raw audit) |
| RR/rebuild.py | cb01749280a7225e0d8cb6a92e17f43205baa500d08d884d31ef1bc68e5689a7 |
| RR/REBUILD_PLAN.json (and run/launch copy) | 3ff00a296057db8f9dca8bdda9882aed24758139d7bf9af39824c7b1041de0ba |
| RR/README.md | c395fc45705552e9c7c639a8c5c0102dcf3c17d9e7c0561ae87c987e9db29d5a |
| RR/ExpectedSurface.lean | f261c361b990403020648d4360e52b901402edf227b5373592da0cccd9a01176 |
| RR/ExpectedAudit.lean | 2a2371601a0c6af75116d85eeeaf1c465b66368d9669913179e1c5d779e4833f |
| RR/finalize_review.py | 2ff30f0a69159abf901cff0f3283b989d8c24f16bdd3435cbbc03283ed25363d |
| R/evidence/AUTHOR_AUDIT.json | c9b39f798bafb52bb53b728fc83790b8fcee11ca56d1bab3c751c2a596c21454 |
| R/run/BUILD_RECORDS.json | d6e08f8769b735ee7b142e153624ccecc8a7bef241c7f070d6a47e0d35ca9303 |
| R/AUTHOR_FREEZE.json | fc04863ac6a39b50df9ab7ae851563560e770c3962e07bafeb2b2e3797e498ee |
| R/AUTHOR_BUILD_PLAN.json (and RR/run/launch copy) | 79c2c319c1f160624cb5aee116c8f859625b5eea53a4a8472127719cc9735835 |
| R/audit_schema.py (parser) | b255836470c35fcb0322281f06bf397f74a379feff0a8c66ac780032f12664e3 |
| RR/ROOT_NATIVE_ADMISSION.json | 5e46b97f0f49f8ed4f765c6efcc450404b6488f6606ae4c4745941290694a425 |
| RR/HARNESS_SOURCE_REVIEW.md | f08335d46f6607ec755a83ea5a18170fde81e91cd0b58472d96e10daab015ce9 |
| source review (scratchpad v298_source_review/REVIEW.md) | 46bfdc13a6abc2463435e1ce17c53cb37785c986bb9f9a8923e16018ac55e283 |

The six RR harness files are byte-identical to my final r2 handback. `INDEPENDENT_BUILD.json` records the plan as 3ff00a29, the runner as cb017492 and the parser as b2558364. It records author_audit c9b39f79 and author_build_records d6e08f87.

## Verified from the evidence alone
1. **Build.**
   - 40 fresh records exist (38 author modules in author order, then ExpectedSurface and ExpectedAudit), every one with returncode 0. `compile_retries` is 0. BUILD_CONTEXT `complete` is true.
   - Each record has argv `lean -j1 -o RR/run/objects/<M>.olean <source>`.
   - LEAN_PATH is the fresh `RR/run/objects` plus the native library roots only. Lean is 4.28.0 (binary 2974847f). Budgets are 1800 s / 16 GB / 1 thread / 90 GB.
   - Wall time was 534.666 s and compiler time 518.120 s.
   - Every retained source, object and log re-hashes. No source changed during its compile.
2. **Author identity.** For all 38 author modules, the fresh source, object and log hashes equal those in the author's `BUILD_RECORDS` (d6e08f87): 0 mismatches. The fresh ProjectedAudit log equals the author's raw audit, 75aacfc9.
3. **Logs.** Every log is empty except ProjectedAudit and ExpectedAudit. ExpectedSurface's log is empty and its returncode is 0. The ExpectedAudit log contains only `V298_` record lines (0 other lines). No log contains `sorryAx`. The only `sorryAx` in INDEPENDENT_BUILD.json is the plan's `forbidden_axioms` entry.
4. **Inventory.** I re-parsed RR/run/ExpectedAudit.log myself, independently of the runner.
   - The candidate block has 823 owned constants, 823 axiom records in exactly-once order and 1635 direct constants over 307 modules.
   - All three lists equal AUTHOR_AUDIT exactly: `owned_constants.records`, `axiom_records` and `direct_constants`.
   - The harness block has 51 harness-owned constants (exactly the 51 required surface names, none missing), 51 axiom records and 184 direct constants.
   - Union of direct modules: 316 = `direct_module_identities`. Counts: owned 823, axioms 823, direct 1635, candidate_direct_modules 307, harness 51, union_direct_modules 316, fresh_modules 40.
5. **Axioms.**
   - Every candidate and harness axiom list is ⊆ {propext, Classical.choice, Quot.sound}.
   - The main theorem `DesertTargetAudit.V298.riemannHypothesis_of_projectedTwoWidthBound` is owned by ProjectedRH. Its axioms are exactly those three, and so are those of `V298Review.main_rh`.
   - No `sorryAx` appears anywhere.
   - The legacy OriginalMellinRH endpoints (`Generations.riemannHypothesis_of_twisted_bound`, `Generations.false_of_twisted_bound_vonMangoldt`) are neither owned nor directly used. This closes my source-review NOTE 4.
6. **Surface.** ExpectedSurface compiled with returncode 0 and an empty log. All of the following therefore elaborated, and any one failing would have errored:
   - its two `run_cmd` checks, each of which fails hard on mismatch. They establish that the main theorem's type is syntactically `ProjectedTwoWidthBound → RiemannHypothesis`, with no level parameters, a sole hypothesis h and the Mathlib conclusion, and that `ProjectedTwoWidthBound` is a closed Prop definition;
   - the 37 `rfl` literal pins;
   - the 14 typed endpoint restatements, including `main_rh`, `main_rh_unfolded` and `combined_endpoint`.

   All 51 surface theorems are enumerated in the harness block with allowed axioms only.
7. **Author evidence consistency.** The fresh author-audit re-parse equals the author's structured inventory. The re-computed author direct-module identities equal `AUTHOR_AUDIT.direct_module_identities` (307). The AUTHOR_FREEZE header and counts, and all 106 files in its map, were checked by the runner, which passed. I also confirmed the freeze map size, 106, read-only.

## GAP from 46bfdc13: CLOSED
The GAP said two things: empty author logs were not build evidence, and upstream objects came from v295 `run/objects`. Both are resolved:
- All 38 modules, including the 23 upstream ones and OriginalMellinRH (from `formal/modern/OriginalMellinRH.lean`), were recompiled from their pinned sources into a fresh objects directory. No candidate or v295 objects were on LEAN_PATH.
- Each fresh object equals the author's object; for example, WindowLPFindings is cc71ca3e.
- The transitive axiom audit is complete and contains only the three standard axioms, with no `sorryAx`.

Object/source correspondence is thus reproduced. Remaining trust boundary: Mathlib and the other native packages are not rebuilt. They are trusted at the frozen native inventory (preparation hash, library paths, Lean 2974847f), as the plan's `closure_boundary` states.

## Scope (exact)
At these bytes:
1. **Unconditional:** the complete projected combined reader satisfies ≤ 13·C0·(1+log(4x)) for every real x ≥ 256 and w ∈ {2, 4}.
2. **Conditional:** the literal `ProjectedTwoWidthBound` (∀ε>0 ∃C X0 ∀x≥X0, |Dtilde x 2 f| + |Dtilde x 4 f| ≤ C·x^ε, with f = Λ − 1) implies Mathlib's `RiemannHypothesis`, with every analytic supplier proved. The only axioms are propext, Classical.choice and Quot.sound.

This is a conditional theorem H ⇒ RH.

## Exclusions (open; not claimed)
- `ProjectedTwoWidthBound` (H) is **unproved**.
- The independent signed projected lower-column law, Σ_{q∈Icc 2 Q} Λ(q)·lowerColumn x w q = O(x^ε) for w = 2, 4, is **unproved**. Given `combined_abs_le`, it is equivalent to H up to O(log x); it is the actual open supplier (NOTE 1).
- The original TwoWidthBound, and the S and moving-height I nodes, are **open**.
- No separate summand bound.
- No unconditional RH claim. This is **not RH and not publication**.
- H is plausibly RH-strength (NOTE 3, heuristic only, not proved in either direction). This unit is a reduction to H, not progress on the uniform transfer or the signed one-height inequality (AGENTS item 7).

## Defects and notes
- **DEFECT: none** in the proof unit or in the fresh evidence.
- **NOTE (prose correction).** My D1 handback said "116 files" in the AUTHOR_FREEZE map; the correct number is 106. The code re-hashes the actual map, so no assertion depended on that number.
- **NOTE (claim wording).** The coordinator's "51 harness modules" is 51 harness-owned constants in one harness module, ExpectedSurface.
- **NOTE (finalizer input).** `finalize_review.py` does not parse REVIEW.md content. It requires `RR/REVIEW.md` to exist and its sha256 to equal its single argument. This file must therefore be copied byte-identically to `RR/REVIEW.md` by Codex's root process before `finalize_review.py <sha256>` runs. The reviewer does not write under R.
- Source-review NOTEs 1–3 stand. NOTE 4 is resolved, per item 5 above.

Root acceptance and integration remain separate decisions; the reviewer does not promote the candidate.
