# V306 Stage C independent review (task v306-sc1-prefix-review)

Reviewer: fresh `rh:reviewer` (Claude, session a3ae392c-6f20-483a-90bf-fe50c31b6c1b), non-author
(the Stage C unit was authored by the Stage C formalizer; this reviewer wrote none of it).
Date: 2026-11-09. Driver at review time: claude a3ae392c (revision 7). Writes: this directory and
`.build/v306-sc1-prefix-review` only. No frozen input, supplier or coordinator file was edited.

## Verdict

**PASS at the stated scope.**

- `prefix_combined_abs_le` (SC1Prefix.lean:359) is an UNCONDITIONAL finite estimate over the actual
  objects: for every real `x ≥ 256`, `w ∈ {2, 4}` and every integer `t ∈ V282.blk x w`,
  `|∑_{⌈x⌉₊ ≤ n ≤ t} (V282.f n + ell x n - beta x - alpha x · log n)| ≤ 40 √x (1 + log 4x)`.
  No hypothesis beyond these three; singleton `t = ⌈x⌉₊` and terminal `t = N x w` included.
- `SC1_L_iff_SC1` (:547) is a hypothesis-free structural equivalence between two OPEN conditions.
  Neither `SC1 σ` nor `SC1_L σ` is asserted anywhere; the unit supplies no independent arithmetic
  estimate; `OneSidedProjectedTwoWidthBound σ` stays open; no RH node moves.

## Reviewed hashes (all reconciled with the task packet and FREEZE.json 8e97130e)

| file | sha256 |
| --- | --- |
| SC1Prefix.lean | 6eb91c695d9389034d33beb02fbf2ed85cf87e24e84db150af497cc4d2da45e7 |
| V306PrefixAudit.lean | 7b0544e2b8ebbed6366321e0eda62660cb56a999e93161923a6f6d7b08ecb8fa |
| check.py | c22c6652b2918ec55f878ddd5e32452566a1550efd985a85860983dfe5d08a2e |
| INPUTS.json | 4b123eff7c69e417835832fa9151e3c729c906b0b3579c358780c45a3422593d |
| FREEZE.json | 8e97130e765ac8c228df86bb97bddaab56411d1f3f4b891db5cbf50ed563be7e |
| evidence/BUILD_RESULT.json | 1ffc9b69bd22a42a81f42199abee8f17a8bb0e42c640caeaededf4727db168ca |
| evidence/AXIOM_AUDIT.json | c40cf1c9a1c3cec969168937e17179f92c0fff44bd47f6658dd9f57b4d0cd28c |
| SC1Endpoint.lean (Stage A, imported unchanged) | 32e35f2568488f5d36b8cc59a48553a67ea01834182f95b786d2ad574205ad53 |
| Stage A FREEZE.json / SC1Endpoint.olean | 0992963c2c2ac6b5… / 6e19c878e19ccad9… |
| ProjectedCombined.lean | caf861d9f60781ff8a9991d52987b4565344a3454408100812330790648252e1 |
| ProjectedArithmeticPrefix.lean | 71b8b783431b4432da589fcf40b963efb17f04c6d98b3b535508db134b3ddb06 |
| ProjectedArithmetic.lean | 7dbcc499f0615747e79e91e113d1c14daf9564c874071b24eccd3d5fece938db |
| ProjectedDescent.lean | 5b3331274ac9cbdea167dc07d28f5ed95576b0f2916797332109aff7eb7abffe |
| FullConvolutionKernel / Abel / Support / Inverse | 301e812f… / 66a76904… / 7d714520… / ddb59b34… |
| WindowLPFindings.lean | 679ea1b519ea3da437b6f475283d216f16fd04e38b7ea7204fa0b537a2185c22 |
| v305 run/BUILD_RECORDS.json | 01cecedff1eafbaf6d8f4d6710175387158f322f802d987ffefb7b7e1450bff6fc |

All 13 pinned suppliers, both Stage A artefacts, the V305 records and all five evidence files hash-match.

## Definition-first check (SC1Prefix.lean against the pinned suppliers)

- `ell x n = (vonMangoldt * V298.tail_E (V295.E x)) n` (:43) is exactly the summand of the V298 reader's
  lower column `Dtilde x w (fun n => (vonMangoldt * tail_E (V295.E x)) n)` (ProjectedDescent:22), with
  `E x = ⌊√x⌋₊` (FullConvolutionSupport:11) frozen at the parent `x`; `tail_E e = P_E e - 1`
  (ProjectedArithmetic:41), `P_E e = h_E e * V295.P` (:11), `h_E` pointwise truncation (:8).
- `V282.f n = Λ n - 1` (WindowLPFindings:33, every prime power), `blk x w = Ico ⌈x⌉₊ ⌈w·x⌉₊` (:36).
- `alpha x = a · hMoment (E x)`, `beta x = a (M3 · hMoment - hLogMoment) - 1` with `hMoment e = ∑_{d ≤ e} h d / d`,
  `hLogMoment e = ∑ h d log d / d` (ProjectedCombined:43-45), `a = 1/Z3` (FullConvolutionArithmetic:18),
  `M3 = ∑' Λ n / n³` (ProjectedArithmeticPrefix:61), `B = Λ * P` (:13), `g n = B n - a (log n + M3)` (:92),
  `G T = ∑_{Icc 1 ⌊T⌋₊} g` (:94).
- The `-1` in `beta` and in `f_add_ell` (:92) is the real constant, not the `ArithmeticFunction` unit:
  `f_add_ell` rewrites `Λ * P_E = Λ + Λ * tail_E` (ProjectedArithmetic:52) and `Λ * P_E = h_E * B`
  (ProjectedArithmeticPrefix:49), then `linarith` on reals. Confirmed by the audited statement
  `(V298.h_E (V295.E x) * V298.B) n - 1 : ℝ`.
- Stage A objects `m, N, Psi, fitted, Flip, SC1, wx_pos, mem_blk_of_le_le` are used unchanged (SC1Endpoint:39-98).

## Theorem-by-theorem semantics (prefix bound)

1. `h_E_B_apply` (:104): for `n ≥ 1`, `(h_E E * B) n = ∑_{d ∈ Icc 1 E} [d ∣ n] h d · B (n/d)` via
   `V295.mul_apply_divisors` (FullConvolutionInverse:41) and the filter identity
   `{d ∈ n.divisors | d ≤ E} = {d ∈ Icc 1 E | d ∣ n}`. Correct (positivity of divisors from `n ≥ 1`).
2. `ite_sub_div_eq_mul_discrepancy` (:129): `[d∣n] X - X/d = X · discrepancy d n` for `n ≠ 0`
   (FullConvolutionKernel:95). Correct.
3. `discrepancy_Icc_abs_le` (:145): `Icc m t = Ico m (t+1)`, difference of two `range` prefixes each `≤ 1`
   (FullConvolutionKernel:107), so `≤ 2`. Triangle route as in R10-14 (c)3 / R10-20 (3). Correct.
4. `log_discrepancy_Icc_abs_le` (:155): `V295.abel_abs_le` (FullConvolutionAbel:8) with `f = log`,
   `g = discrepancy d`, `B = 1`, on `Ico m (t+1)`; variation telescopes to `log t - log m`
   (`log` monotone, `m ≥ 1`), total `|log t| + |log m| + (log t - log m) = 2 log t`. Correct.
5. `divisible_prefix` (:185) by induction with `Nat.succ_div`; `g_progression_Icc` (:196):
   `∑_{Icc m t} [d∣n] g(n/d) = G(t/d) - G((m-1)/d)` with natural division, empty progressions included
   (`sum_Icc_eq_sub` needs `1 ≤ m ≤ t+1`). Correct, including `d = 0` (both sides vanish).
6. `G_nat_abs_le` (:202): `k = 0` via `G_zero`; `k ≥ 1` via `G_abs_le` (ProjectedArithmeticPrefix:297)
   and `log k ≤ log 4x`. Correct.
7. `cell_eq` (:217): exact per-divisor identity. For `d ∣ n`: `B(n/d) = a(log n - log d + M3) + g(n/d)`
   (`Nat.cast_div`, `Real.log_div`); the affine part factors as `a (log n + M3 - log d) · discrepancy`.
   For `d ∤ n`: `-(1/d) a (…) = a (…) · (-1/d)`. Sums split; `g`-progression by item 5. Correct.
8. `cell_abs_le` (:249): `|M3 - log d| ≤ 2 + log 4x` from `M3_nonneg`, `M3_le_two` (:83, :86) and
   `cutoff_log_bounds` (ProjectedCombined:394, needs `256 ≤ x`, `d ∈ Icc 1 (E x)`); `0 ≤ a ≤ 1`
   (:223, :227); two `G` values at `t/d ≤ t < 4x` and `(⌈x⌉₊-1)/d ≤ ⌈x⌉₊ < x+1 ≤ 4x`.
   Total `2L + 2(2 + L) + 2(10 + 5L) = 24 + 14L`, `L = log 4x`. Matches the frozen constant.
9. `main_term_eq` (:304): `∑_d h d (1/d) a (log n + M3 - log d) = a(M3 hM - hLM) + a hM log n`. Correct.
10. `Rsum_eq_sum_cells` (:323): termwise `f + ell - beta - alpha log n = ∑_d h d · (cell summand)` using
    items 1, 9 and `-1 - beta = -a(M3 hM - hLM)`; then `Finset.sum_comm`. Correct for every `t`.
11. `blk_lt_four_mul` (:352): `t < ⌈w x⌉₊ ⇒ (t:ℝ) < w x ≤ 4x`. Correct.
12. `prefix_combined_abs_le` (:359): `|Rsum| ≤ (∑|h d|)(24 + 14L) ≤ √x (24 + 14L) ≤ 40 √x (1 + L)` using
    `h_abs_sum_le` (ProjectedCombined:388), `E_le_sqrt` (FullConvolutionSupport:21), `L ≥ 0`. Correct.

Every step of the paper plan (CODEX_RESULT_R10-13, R10-15) and the reviews (ANTIGRAVITY_REVIEW_R10-14 (c),
R10-20 (3),(5)) is realised in Lean with the stated constants; the three R10-20 guardrails (real `-1`,
`Icc → Ico (t+1)` for Abel, natural-division reindexing) are all honoured.

## Transfer `SC1_L_iff_SC1`

- `SC1_L` (:71) has exactly the Stage A `SC1` quantifier structure (SC1Endpoint:67-78): `σ = ±1` conjunct;
  `∀ ε > 0, ∃ C X0, 0 ≤ C ∧ 256 ≤ X0`; `∀ x ≥ X0`; `∀ w ∈ {2,4}`; `∃ k c1 c2, Flip x w k ∧ …`; same
  exponent `(1/2 : ℝ) + ε`; `Psi (fitted c1 c2)` replaced by `Psi (fittedL x c1 c2)`; signs `-σ` on the head
  `Ico (m x) k` and at the terminal `N x w`, `+σ` on the tail `Ico k (N x w)`.
- `Psi_fittedL_eq` / `Psi_fitted_eq` (:389, :404): `Psi (fittedL x (β-c1) (α-c2)) = Rsum - Psi (fitted c1 c2)`
  and symmetrically, pure algebra on the summands; `fitSwap` is an involution (:86).
- `one_add_log_le_rpow` (:412): `1 + log 4x ≤ (1 + 4^ε/ε) x^ε` for `x ≥ 1` (`Real.one_le_rpow`,
  `Real.log_le_sub_one_of_pos` on `(4x)^ε`, `Real.mul_rpow`). `Rsum_abs_le_rpow` (:429):
  `|Rsum x n| ≤ 40 (1 + 4^ε/ε) x^(1/2+ε)` for `n ∈ blk`, via `Real.rpow_add`, `Real.sqrt_eq_rpow`.
- `SC1_L_of_SC1` (:457) and `SC1_of_SC1_L` (:502): same `X0`, same `k` and `Flip` witness, fit
  `(β x - c1, α x - c2)` in both directions, constant `C + 40 (1 + 4^ε/ε)`. Each of the three inequalities
  is `σ'·(Rsum - Psi) = (-σ')·Psi + σ'·Rsum ≤ C x^(1/2+ε) + |Rsum|` with `sigma_mul_le_abs`; memberships
  `n ∈ blk` from `m x ≤ n ≤ N x w` (`mem_blk_of_le_le`, `wx_pos`, `Flip`'s `m < k < N`). Signs verified
  for head, tail and terminal in both directions. Only `prefix_combined_abs_le`, the fit algebra and Stage A
  bookkeeping are used; no hidden premise, no numerics, no kernel facts.
- Confirmed: neither `SC1 σ` nor `SC1_L σ` is asserted; `SC1_L_iff_SC1` has no hypotheses.

## Hidden premises, scope, vacuity

- The prefix bound has no premise retaining the target estimate; it is a divisor-sum / discrepancy
  argument over `d ≤ E = ⌊√x⌋₊` and loses nothing of the actual objects (all prime powers, exact cutoff).
- The equivalence is content-free with respect to SC1's truth: `O(√x log x) ≪ x^(1/2+ε)` makes the two
  sides interchangeable; this is exactly the packet's stated scope ("structural transfer").
- Minor documentation notes (no correction): `peak_rss_kb` in BUILD_RESULT.json is `ru_maxrss` in bytes on
  macOS (5.61 GB), as the packet already reads it; `DesertTargetAudit.V298.g.eq_1` is an equation lemma
  generated inside module `SC1Prefix` and is correctly counted among its 57 constants.

## Build and axiom reproduction (fresh, not reused)

Command (status checked first: slot free): `python3 -B tools/rh_collab/rh_collab.py run --host claude
--session a3ae392c-6f20-483a-90bf-fe50c31b6c1b --task v306-sc1-prefix-review --workspace
/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v306-sc1-prefix-review --memory-gb 8
--threads 2 -- python3 -B <frozen check.py c22c6652> --output <workspace>`; wrapper exit 0, slot released,
no live processes afterwards. Backend: native pinned Lean 4.28.0 (commit 7e01a1bf, binary 2974847f…),
Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365, LEAN_PATH over the hash-verified Stage A object and the 42
hash-verified V305 release objects; `lean -j1`, default limits; no lake, no network.

- Result `PASS`, exit 0 for both targets; peak RSS 5.61 GB.
- Objects identical to the author's and to FREEZE.json: `SC1Prefix.olean`
  0028974fcc886ee413b15b09443975da96cc585a4a857a345d0b3c2064edf8e6, `V306PrefixAudit.olean`
  7d005a18e20df8fd9d26d57045b4bb446c5269801aaee324dba71739989aba4f.
- `SC1Prefix.log` empty (e3b0c442…, no warnings); `V306PrefixAudit.log` byte-identical to the frozen one
  (d32be7e21ee48bff…).
- Axiom audit: 57 constants of module `SC1Prefix` (35 named declarations + 22 auxiliary `_proof_`/`_simp_`/
  `eq_1` constants), one record each, all 25 check.py endpoints present, union exactly
  {`Classical.choice`, `Quot.sound`, `propext`}; records identical to evidence/AXIOM_AUDIT.json.
  Direct dependencies only in Init/Mathlib and the pinned project modules (FullConvolution{Abel,Arithmetic,
  Inverse,Kernel,Support}, ProjectedArithmetic, ProjectedArithmeticPrefix, ProjectedCombined, SC1Endpoint,
  WindowLPFindings); identical to the frozen record.
- Review evidence: `.build/v306-sc1-prefix-review/BUILD_RESULT.json`
  090e3293bcfc32d74b4ff20c76f7908ab2b4b3de224dc2de39346753b13d5e57,
  `.build/v306-sc1-prefix-review/AXIOM_AUDIT.json`
  22b924b43ad9dc971710a061ed05fff2a80c6eb7dbb3c404964e30e39d7b64ea (differ from the author's only in
  timestamps/paths), `WRAPPER.log` in the same directory.

## Unresolved hypotheses (open suppliers kept by the premises)

1. `SC1 σ` ⇔ `SC1_L σ` — open arithmetic estimate; the equivalence proves neither.
2. Stage B positivity / Flip-existence facts — untouched here (not used, not asserted).
3. Inherited: V305 release chain and Stage A at their recorded statuses.

## Recommendation

Root may integrate Stage C: `prefix_combined_abs_le` as a completed unconditional finite theorem over the
intended objects (promotion level is root's/STATE's call), `SC1_L_iff_SC1` as a structural equivalence of two
open hypotheses. No change to the status of `OneSidedProjectedTwoWidthBound σ` or any RH node.
