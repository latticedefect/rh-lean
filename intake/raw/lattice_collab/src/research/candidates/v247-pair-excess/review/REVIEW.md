# V247 pair excess: independent review

Reviewer: fresh rh:reviewer subagent (Claude), not the author. Requested by root (driver session a3ae392c-6f20-483a-90bf-fe50c31b6c1b). Date: 2026-11-04.

## Verdict

**PASS at the stated scope.** This is a kernel lemma about the displayed `pairKernel`, plus a bridge to the unchanged `DesertTargetAudit.fixedZeroKernel`. It is not an explicit formula and not Theorem N. It says nothing about zeta zeros or node I. No corrections are required.

## Reviewed hashes (all match FREEZE.json ad24b95d…191c)

| File | SHA-256 |
| --- | --- |
| PairExcess.lean | 9be83fbc51ce2e8b3b2e736aa0f7b010693585327fc482ff7217c669041354ea |
| PairExcessBridge.lean | 3b2f632b09fe391b1715b0b28018be6a4c6f785e5f7a4b5521e91d94aa3e8d0f |
| Audit.lean | 8a9ce0ff13bf2224a403acdfa06ae42f764a40a5d26b21a947594e8f271293e2 |
| check.py | 612be3c58fcc9b2e22c94be2265bacc325f6777c5fcbd552714685354e552d17 |
| INPUTS.json | 47376eb7d538eae5b3710e82dd2ffa7bc4a502e7906af5526fbebdb06747540d |
| TASK.json | 166e205d94b4cdb81b4316312424b2ce763372af53b75254603e928c1f47dddc |
| PACKET.json | c5fa222a4cea500c3e8388374ad11d18f3ad879d278e192bfc4c34091a4c350e |
| formal/modern/FixedHeightDefect.lean | 4232a7b13e139044c6f0829c0c37d841eef2164c42716df9d978777baa8b3c24 (identical to the V116 copy) |
| formal/modern/ActualGate.lean | e834a876d0274420fa71dd57f38ab0169e7ae435480eccaeeb752c6c8fb3c435 |
| V246 REPORT.md / ROOT_NOTE.md | 06649043…eb755 / 765c0a04…ac6f6 |

The worktree HEAD is fded57b, the parent commit given in TASK.json. `git status` shows only the untracked candidate directory, so formal/ has no tracked changes.

## Statement match

- `pairKernel` (PairExcess.lean:24-26) is `(exp((δ+iu)L) − 1)/((δ+iu)² L)`. All three parameters are real and cast explicitly to ℂ, as intended.
- `pairExcess_re_le` (PairExcess.lean:385-387) matches the intended statement exactly:
  - variables `(δ u L : ℝ)`;
  - hypotheses `0 < L`, `|δ| * L ≤ 1` and `u ≠ 0`, with no further premises;
  - conclusion `|(k δ + k (−δ) − 2 k 0).re| ≤ 36 δ² L min(L², 1/u²)`.
  It also agrees with V246 REPORT.md Lemma L1.
- Hidden premises: none. The helper lemmas have hypotheses only on their own arguments, and each one is discharged inside the proof (lines 331, 343, 357, 390-392).
- Non-vacuity:
  - The hypotheses are satisfiable, for example δ = u = L = 1.
  - The bound does not follow trivially. Its right side is O(δ²), whereas Re k(±δ) are each O(L) in size. The `.re` is essential: in the small-|uL| case, the 1/w part has a purely imaginary, nonzero second difference (lines 315-327).
- The constant 36 covers both regimes. The large-|b| case uses 11e + 6 < 36 (line 235). The small-|b| case bounds ‖F″‖ by 2 (line 304).

## Bridge

- `fixedZeroKernel_eq_pairKernel` (PairExcessBridge.lean:13-18) unfolds the imported `DesertTargetAudit.fixedZeroKernel` from formal/modern/FixedHeightDefect.lean:14-16, with source hash 4232a7b1.
- The bridge does not redefine the kernel and introduces no shadowing name.
- check.py:159-162 ties the upstream inventory record to the pinned hash, and check.py:95 ties it to the hash-checked upstream olean.
- In `fixedZeroKernel_pairExcess_re_le` (PairExcessBridge.lean:21-29), the hypothesis `1 < X` gives `0 < log X`, and `gamma ≠ t` gives `gamma − t ≠ 0`. The statement has u = γ − t and L = log X.

## Build and axioms (fresh rerun, not reused)

- Command: `PYTHONDONTWRITEBYTECODE=1 python3 -B research/candidates/v247-pair-excess/check.py --output .build/v247-author-review-indep-01 --upstream .build/source-rebuild-final-2026-10-31 --docker`, run in the background.
- The output name has to match `v247-author-*` because check.py:60 requires it. The frozen script was not modified.
- Environment:
  - offline image sha256:615d1fbc…bcea with `--network none` and `--memory 10g`;
  - Lean 4.28.0, commit 7e01a1bf;
  - pinned dependency HEADs;
  - default limits;
  - all 251 upstream modules hash-verified.
- Result: PASS, exit 0, wall time 16 s. Peak RSS per target: 2,854,356 kB (PairExcess), 6,276,624 kB (PairExcessBridge) and 6,312,460 kB (Audit), so the maximum was about 6.0 GiB. The RSS figures include mmapped .olean pages.
- The objects are bit-identical to the author's build: PairExcess 90ac1bf0…, PairExcessBridge d3d53e87… and Audit 9e189531…. The Audit.log hash is identical too (e9330501…).
- Audit.lean collects every constant defined in the modules PairExcess and PairExcessBridge, 56 in total, including generated and private ones. It runs `collectAxioms` on each.
- Axiom results:
  - 35 constants use `[propext, Classical.choice, Quot.sound]`;
  - 21 use `[propext]`;
  - none uses any other axiom.
- Coverage is enforced by check.py:198-204.
- The source scan found no `sorry`, `admit`, `native_decide`, `set_option`, `axiom`, `implemented_by` or `extern`. PairExcess imports only Mathlib, and the bridge imports only {PairExcess, FixedHeightDefect}.
- Evidence: .build/v247-author-review-indep-01/BUILD_RESULT.json (ed7e7c0f…44702). The host log is copied to review/HOST.log and the rebuild Audit.log to review/Audit.log.
- review/VALIDATION.json follows the V235 release schema read by tools/verify_current_proofs.py. review/check_review.py generates it from the rebuild output; that script does not build anything. It re-parses Audit.log, checks the record against FREEZE.json and the author's BUILD_RESULT.json, and fails on any mismatch.
- Afterwards no containers or processes were left running.

## Open suppliers

None for this lemma. The bridge's transitive closure includes ActualGate and FixedHeightDefect. Every constant in that closure is axiom-audited, and `fixedZeroKernel` itself is a plain definition. V246 Theorem N, the explicit formula F1, ordinate counting Z1/Z2 and FE stay open and outside this scope.
