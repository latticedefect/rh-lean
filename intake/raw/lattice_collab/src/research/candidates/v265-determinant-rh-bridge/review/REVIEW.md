# V265 (P-DB1) independent review 02: re-freeze f19d66bd

Reviewer: claude rh:reviewer, an independent non-author. I did not author V265, and I am not the review-01 reviewer.
I read the superseded review at `.build/v265-review-01-superseded/` only for its probe approach. Every check below was rerun.

## Verdict

**PASS at the stated scope.**

- `riemannHypothesis_of_twoWidthBound (h : TwoWidthBound) : RiemannHypothesis` is a proved **conditional** Lean bridge. Its target is Mathlib's root `RiemannHypothesis`.
- Its only substantive supplier is the open stated Prop `DesertTargetAudit.V265.TwoWidthBound`. `mean_bound` and `block_bound` are conditional on the same Prop.
- The normalization (4 theorems), `mem_blk`, `adjacent_identity`, `coef_lower`, `cutoff_recovery` and `psum_symTwist_zero` are unconditional.
- The unit closes no RH node: S and I stay open. It is a reformulation-type reduction (AGENTS.md item 7). It is not a uniform transfer and not a signed one-height inequality.
- Map line: `TwoWidthBound — OPEN --(proved conditional bridge)--> RH`.
- Corrections: none.

## Reviewed hashes

- FREEZE.json: `f19d66bd8c854cbc73e6b0850719e1d0686c9902e0b3ac62cd17ba3ca6a50044`. All 14 listed files match in both sha256 and byte size.
- MertensNormalization.lean: `908a81b8b0aeb9c605c613d6312848a22fe1665fe6d6ead3ee86f88df0ab8fbd`.
- DeterminantRHBridge.lean: `d475087381f5425958ac51beb686be0eb5e7f3886c00f216c24f03a7359ef56c`.
- Audit.lean: `e67b1d0346fb26814cbb1545ae9a8c938ce1cf5a64078b28860b48fdc31c46c5`.
- check.py: `40ff5a4d3a85e944afbc2228e9177285ab500687f279ec200fde175bca0850d8`.
- INPUTS.json: `ea90303c…`. TASK.json: `cc98629f…`. The evidence/* hashes are as listed in FREEZE.
- PACKET.json: `3ab859c4…`. DERIVATION.md: `8a87c959…`.
- OriginalMellinRH.lean: `30f91925…`, unchanged. Its upstream object is `60ed0223…`, hash-verified by the build.
- Rigidity.lean: `d9701f60…`.
- Author build: `.build/v265-author-02/BUILD_RESULT.json` `01fa0be5…`, which matches FREEZE.

## 1–3. Definitions, statements and target

`review/ReviewProbe.lean` was compiled in the pinned image against the fresh objects. Log: `review/ReviewProbe.log`, a copy of `.build/v265-review-02-probe2/ReviewProbe.log`.

**Method.** The probe elaborates the PACKET text independently. It then compares the result with the frozen constant using `Expr ==`, which is alpha-equivalence with no unfolding.

**Theorem types.** All 12 endpoint types are structurally identical to the PACKET `statements`. The prose statements `adjacent_identity` and `coef_lower` were compared with h and H written as the explicit block sums.
- None has a hidden premise.
- The sources contain no `variable`, instance or structure hypotheses.
- `cutoff_recovery`'s `hb` is exactly the packet's premise, which is `block_bound`'s conclusion.

**Definition types.** The types of `f`, `blk`, `detBlk`, `TwoWidthBound` and `meanBlk` are structurally identical.

**Definition bodies.**
- The bodies of `f` and `blk` are structurally identical.
- The bodies of `detBlk`, `TwoWidthBound` and `meanBlk` differ in one way only: the Prop-valued `Nat.AtLeastTwo` instance proofs for the numerals 2 and 4 are abstracted into `detBlk._proof_1` and `TwoWidthBound._proof_1`. This is normal declaration-time proof abstraction.
- After those proof terms are normalized, the raw terms are equal. They are also definitionally equal at reducible transparency.
- This is not a semantic difference.

**TwoWidthBound.** `TwoWidthBound` is DERIVATION.md's hypothesis (lines 32–33) verbatim: ∀ε>0 ∃C X₀ ∀x≥X₀, |Δ_{blk x 2}|+|Δ_{blk x 4}| ≤ C x^ε. It is neither strengthened nor weakened.

**blk.** `mem_blk` proves `n ∈ blk x w ↔ x ≤ n ∧ n < w x` for all real x and w, so `blk x w` is {n : x ≤ n < wx}.

**Main theorem target.**
- The target resolves to `RiemannHypothesis`, defined in `Mathlib.NumberTheory.LSeries.RiemannZeta`.
- The proof applies `Generations.riemannHypothesis_of_twisted_bound 0`.
- That theorem and psum, symTwist, twist and vonM are all defined in the module `OriginalMellinRH`. Its hypothesis is `∀ε>0, psum (symTwist (vonM-1) t) =O[atTop] (·^ε)`.
- `psum_symTwist_zero` identifies the t = 0 instance with 2·Σ_{Icc 1 ⌊X⌋₊} f(n) n^{-1/2}.

## 4. Normalization

- `MertensNormalization` imports `Mathlib` only. The import check is in check.py, and the source was read.
- I independently recomputed the direct-dependency list in the fresh `Audit.log`. It has 460 constants across 106 modules: Init, Batteries and Mathlib only, with no OriginalMellinRH, Generations or owned module.
- That list is set-equal to `evidence/NORMALIZATION_DEPENDENCIES.json`.
- Its transitive axioms are {propext, Classical.choice, Quot.sound}.

## 5. Fresh build

- Command: `PYTHONDONTWRITEBYTECODE=1 python3 -B research/candidates/v265-determinant-rh-bridge/review/check_build_review.py --output .build/v265-review-02 --upstream .build/source-rebuild-final-2026-10-31 --docker`.
- Docker flags: `--network none --memory 10g --pull never --platform linux/arm64`, image `sha256:615d1fbc…`, Lean 4.28.0 (commit 7e01a1bf), default limits.
- Exit 0, status PASS, wall time 39 s, peak RSS 6486956 kB.
- 251 upstream modules were hash-verified.
- `review/check_build_review.py` is a copy of the frozen check.py with these changes and no others:
  - ROOT is set to `parents[4]` and SOURCE to `parents[1]`, because the file lives in review/.
  - The output prefix is `v265-review-` instead of `v265-author-`.
  - The docker script path points to the review copy.
  - It adds a record, `frozen_check_py_sha256`. The value recorded is `40ff5a4d…`, the frozen check.py.
- Results:
  - BUILD_RESULT `.build/v265-review-02/BUILD_RESULT.json` has sha256 `2c3d240e17518212689e171dfb74428a4694e96213be0a7bfed60e7c2f20366c`.
  - The three `.olean` objects are byte-identical to the author's: `e5105e27…`, `cba755a8…` and `3bf721d3…`.
  - `Audit.log` is byte-identical to the author's (`6c06cf16…`).
  - The module logs are empty.

## 6. Axiom audit

- Every constant defined in MertensNormalization (23) or DeterminantRHBridge (61) has exactly one `collectAxioms` record: **84 records for 84 constants**.
- That inventory is identical to the author's `declarations`, and the records are identical to the author's `complete_constant_axioms`. All 12 endpoints are among them.
- Axiom union: **{propext, Classical.choice, Quot.sound}**.
- There is no sorryAx, `Lean.ofReduceBool`/native_decide, custom axiom or raised limit.
- My probe made its own count of the owned constants: 84 constants, none of them axiom, opaque, quot, unsafe or partial, with the same axiom union.

## 7. Re-freeze diff

- I recovered the superseded `Audit.lean` (`5d87aa0d…`, which matches the author-01 build record) at `.build/v265-author-scratch/Audit.lean`.
- The diff removes the 12 `#print axioms` endpoint lines and amends one comment. Nothing else changed.
- I reconstructed the superseded check.py from review-01's declared copy. It hashes to `c3cd8ddc…`, which equals author-01's `check_script_sha256`.
- Its diff to the frozen check.py is confined to the axiom-coverage block. The new block requires `sorted(declarations) == sorted(record declarations)`, which means exactly one record per constant.
- All other enforcement is unchanged:
  - input pins;
  - the upstream 251-module verification and the supplier audit;
  - the Lean version and dependency HEADs;
  - the forbidden-token scan;
  - the import checks;
  - the defining-module coverage;
  - the endpoint inclusion;
  - the normalization-dependency exclusions;
  - the forbidden-axiom check;
  - the memory cap.
- The math sources are byte-identical to the author-01 build sources.
- The new Audit.lean audits every constant through `collectAxioms`, the function `#print axioms` uses. This covers more than the packet's "#print axioms for every listed theorem".

## 8. Declared deviations

All are acceptable.

1. **`noncomputable def blk`.** This is only a compiler marker. The body is structurally identical to the packet's.
2. **Constant log 4 + 4.** It is sharper than the paper's constant. The paper's log 4 + 6 is also proved, and the packet's existential is verbatim.
3. **Rigidity.lean.** I compared lines 68–98 of Rigidity.lean with MertensNormalization.lean:30-62. The proofs are identical apart from the namespace and doc comments. They are cited and not imported.
4. **`Chebyshev.psi` unfolded.** It is closed by `rfl`, the kernel checks it, and no statement changes.
5. **Helper lemmas.** All are audited among the 84 constants. None is a hypothesis or a structure field.

## Repo-verifier compatibility

- `review/VALIDATION.json` has `status` PASS, `exit_code` 0, distinct `author` and `reviewer` fields, `freeze.sha256` f19d66bd…, and `declarations` and `complete_constant_axioms` equal to the author build's.
- `review/` holds byte copies of BUILD_RESULT.json, HOST.log, Audit.log, MertensNormalization.log and DeterminantRHBridge.log.
- The generator is `review/check_review.py`.

## Process note

- One early search command of mine included `find / -name Audit.lean -path '*v265*'`. I stopped it within about two minutes.
- It lists names only. Its output was filtered, no file under /Volumes/personal_folder was opened or read, and nothing was written.
- The superseded Audit.lean was found instead in `.build/v265-author-scratch/`.
- The first probe run, `.build/v265-review-02-probe/`, used a stricter version of the probe that stopped on the proof-abstraction difference. The rerun in `-probe2` adds diagnostics.
