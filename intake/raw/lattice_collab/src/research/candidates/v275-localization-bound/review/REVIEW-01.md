# V275 localization bound: independent review 01

- Reviewer: a fresh rh:reviewer subagent, launched by the claude driver session
  a3ae392c-6f20-483a-90bf-fe50c31b6c1b. I am not the author (the author was an rh:formalizer
  subagent). I did not write or edit any candidate source, packet, paper or V265 file.
- Date: 2026-11-05 (UTC).
- Driver check: `rh driver check --host claude --session a3ae392c-...` returned rc=0 (claude
  drives, revision 3).
- Files written: only this directory (`REVIEW-01.md`, `ReviewProbe.lean`, `ReviewProbe.log`,
  `BUILD-review-01.host.log`), plus the build output `.build/v275-review-01/`.

## Verdict

**PASS at the stated scope.** `DesertTargetAudit.V275.localization_bound` is an unconditional
Lean proof (Mathlib only) of the noncoprime localization bound (L). It matches PACKET.json
`exact_statement` verbatim and is stated over the intended objects. `localization_bound_two` and
`localization_bound_four` are the literal instances w = 2 and w = 4. This is a structural
bound on the noncoprime pair part. It advances neither the signed bound (S) nor the RH
implication (I). V265 `TwoWidthBound` stays OPEN. No premise holds back an open supplier. I
found no corrections.

## 1. Frozen integrity

All 13 entries in FREEZE.json `files` match on both sha256 and byte length (re-hashed by the
reviewer). Other hashes:

| File | sha256 |
| --- | --- |
| FREEZE.json | a7c10e4a15f239fc5ccf639b08666e266f49d2fe3a3f1d571628a4006c813e2c |
| LocalizationBound.lean | 24c65a9cd7bae93c333719b10e190caeede505df4899e0e42ee40188dbfe9d3e |
| Audit.lean | b472780efb521cf573e4331ac9ee6c1a97f8961f3dda003f4c4fa386d39c9276 |
| PrintAxioms.lean | 73e565c2962546d27961167fc77fb4a1727a32c5046266681f82954bf7d6660d |
| check.py | ddd1b3598812a37aa601e09a777f613adad08e7d85e84d49e5ac24f0eff62328 |
| TASK.json | 69b474a03993deb1e07a274325949319b19f91074c2226ec64d070fc216e021c |
| INPUTS.json | d35a2310b2b2151a454eff595b35bdcf8e23c2172b79722808da440c0bcc9ba1 |
| PACKET.json (authority) | a6ebd6f96f4080b6dbeccf06961c32373df099e1cd3f477d5280b7cdb2b96ad2 (= FREEZE `packet_sha256`) |
| PROOF_L.md | 7a193759c517414cff97cbac80255543d6da86c09983ac4dfc4c1ab1b5746b18 (= PACKET/INPUTS) |
| V265 DeterminantRHBridge.lean | d475087381f5425958ac51beb686be0eb5e7f3886c00f216c24f03a7359ef56c (= INPUTS) |

## 2. Statement (LocalizationBound.lean:333-338)

- The source text equals PACKET `exact_statement` token for token. check.py also confirms this
  on the host: it compares the embedded string byte for byte with the packet field, and the
  result was `packet_exact_statement_check: PASS` in my run.
- The elaborated `#check` in PrintAxioms.log agrees with that statement.
- Quantifiers and hypotheses: `∀ x w : ℝ`, `hx : 2 ≤ x` and `hw : 1 < w` only. Nothing is
  hidden. No section `variable`s or instances are in scope.
- Domain: `(blk x w ×ˢ blk x w).filter (q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2)`. These are the
  ordered pairs m < n of the block with gcd > 1.
- Summand: `|Λ q.1 − Λ q.2| * ((√↑q.2 − √↑q.1)/(↑q.1 * ↑q.2))`.
  - Λ is `ArithmeticFunction ℝ`, so the `: ℝ` ascription is not a coercion.
  - The ℕ→ℝ casts sit on m and n inside `Real.sqrt` and in the product.
  - Sums and absolute values are taken in ℝ.
- Right side: `(√w − 1)/√x · ((w − 1)·L·(1 + L) + w·L)`, with `L = Real.log (w * x)`. This
  is V266 RESULT step 1 (L) exactly. The conclusion is not weakened.
- Corollaries (lines 410-425): the literal substitutions w = 2 and w = 4. The `2 − 1` and `√4`
  terms are left unsimplified. Each is proved directly from the main theorem.

## 3. Intended objects

- `blk` (line 30) is V265 DeterminantRHBridge.lean line 29 byte for byte. Two things check
  this:
  - check.py checks the line and the V265 hash.
  - My probe proves `blk = fun x w => Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊` by `rfl`.
- `mem_blk` and `card_blk_le` have V265's statements and proofs.
- Λ is Mathlib's `ArithmeticFunction.vonMangoldt`. The probe resolves its defining module to
  `Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt`, and it is not redefined locally.
- Pair set: the probe proves `filter_eq`, which says the `1 < gcd` filter equals the
  `q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2` filter. It also derives a restatement in that
  noncoprime form with an explicit L (`restated`) from `localization_bound`. This is the p_B
  pair set of V273/V274 (V274 PACKET.md:42, with g = Λ).
- `charge` is a proof helper only. It does not appear in the main statement.
- Nothing is a surrogate.

## 4. Proof hygiene

- The source has no `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `unsafe`,
  `implemented_by`, `extern`, `set_option`, attributes, macros or instances (reviewer grep,
  none found). check.py's token scan agrees.
- Probe of constant kinds: all 38 constants of the module are 36 theorems and 2 definitions
  (`blk`, `charge`), both `DefinitionSafety.safe`. There are no axiom or opaque constants.
- Lean default limits apply. The defining module compiles with an empty log (no warnings).

## 5. Reproducible build (rerun, not reused)

- Command, run from the worktree:
  `python3 research/candidates/v275-localization-bound/check.py --output .build/v275-review-01 --docker`
- Environment:
  - Image `sha256:615d1fbc…`, `--network none`.
  - Lean 4.28.0 (commit 7e01a1bf).
  - Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365, with dependency HEADs verified clean.
- Result: exit 0, `status: PASS`, 38 constants, peak RSS 6.39 GB.
- The review build is bit-identical to the author build:
  - Object sha256s are identical: LocalizationBound 90f494e0…, Audit cc0d7a50…,
    PrintAxioms 3ce981a4….
  - Log sha256s are identical: Audit.log c52c4584…, PrintAxioms.log 5865eae6…,
    LocalizationBound.log is empty.
  - The 38-declaration inventory is identical.
- `.build/v275-review-01/BUILD_RESULT.json` sha256 is
  cdd47b47e4b93bba1bd6a3b4cb08d4530fe9d63e853f410f73ab5d331beb971b. Its timestamps and paths
  differ from the author's file.
- The host log is in `BUILD-review-01.host.log`.

## 6. Transitive axioms

- Audit.lean runs `Lean.collectAxioms`, which is transitive through Mathlib, on every constant
  defined in `LocalizationBound`. That covers 38 of 38, including the generated `_proof_*` and
  `_simp_*` constants and `blk.eq_1`.
- The union of their axioms is {propext, Classical.choice, Quot.sound}.
- `#print axioms` on the three main theorems gives `[propext, Classical.choice, Quot.sound]`.
  My probe repeated this independently for `blk`, `charge`, the three main theorems and the
  reviewer lemmas `filter_eq` and `restated`, with the same result.
- The direct dependencies are 620 constants, all in Init, Batteries or Mathlib modules. No
  project module is imported.

## 7. Paper vs Lean

- The 7 deviations in TASK.json and FREEZE.json are proof-route changes only:
  - per-pair charging by a four-way IsPrimePow case split, with disjoint swap images;
  - the c·x form, closed by `field_simp`;
  - injecting the multiples of p by b ↦ b/p;
  - minFac fibres over Icc 1 M, with `Nat.log p M` in place of k_max and `harmonic_le_one_add_log`;
  - copying V265's lemmas.
- None of them changes the statement, the objects or the constant.
- PROOF_L.md stays a `paper_argument`. The Lean proof is the certification.

## 8. Scope wording

- TASK.json `scope`, FREEZE.json `scope` and the BUILD_RESULT `scope` all say "advances
  neither S nor I; TwoWidthBound stays OPEN".
- The module docstring (lines 3-23) claims only the bound and how it is proved.
- No unit file claims transfer, signed control or RH.
- TASK.json `evidence_level` is still `lean_candidate`. Promotion to `lean_verified` is for root
  and canonical STATE after this PASS.

## Notes (non-blocking)

- check.py's supplementary token regex (check.py:133) does not include `opaque` or `unsafe`.
  This review covered that gap with the constant-kind probe. It does not affect this unit.
- The intended use (V273/V274 window LP) applies (L) to g = Λ only. As V273 PACKET.md:34
  cautions, the theorem says nothing about general g.
