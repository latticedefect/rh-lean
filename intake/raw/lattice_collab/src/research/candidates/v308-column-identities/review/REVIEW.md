# V308 independent review: face-free column identities and renormalization

Reviewer: fresh non-author `rh:reviewer` (Claude, root session a3ae392c-6f20-483a-90bf-fe50c31b6c1b drives).
Task packet: `lattice-graph/research/rh-coordination/plugin-runtime/tasks/v308-review.json`.
Date: 2026-11-09.

## Verdict

**PASS at the stated scope**: `lean_candidate` structural unit (unconditional finite
identities and rearrangements of the already proved V298 bounds over the pinned
V282/V295/V298 objects and the frozen V307 `TransferTail`). No estimate on any signed
reader, no SC1, no (CI), no RH claim is made or implied by any statement or docstring.
The V305 one-sided sparse premise, SC1, (CI) and every RH node remain open; nothing in
V308 moves them. Completion of this review does not prove the parent obligation or RH.

## Reviewed hashes (all reconciled with the packet and FREEZE.json)

| File | sha256 |
| --- | --- |
| FREEZE.json | 6398694d1cedddbd800e58e4f88706893ce692ec9f9bb56a1ca49f13209554c9 |
| ColumnIdentities.lean | f498cb4aaab225ade2e6b0c13b5eae8a7c5b4ea2606d163ab5a208692b05c2d4 |
| Renormalization.lean | 731e49cf2caa4f57e490539cec6525ccfc556f54f8c4e83491ebf6c322891546 |
| V308Audit.lean | b89cefe5258e8dc3f5160018e026da3c7c208cb162e1a1bbdce75f8569b97dcd |
| check.py | c2810cd40ab27ac00ad0a9332286fc9012450bfee1fa60f8cc1aac500daf1c59 |
| INPUTS.json | 97eee807c5c60237104893025ac57d226527d04f51751151a36b4082fed24bbf |
| evidence/BUILD_RESULT.json | a5464567ac30211f10cbd8bd058da6076f7d8ce91db0b04d5eef4473dce32ac5 |
| evidence/AXIOM_AUDIT.json | 776d9a383a16e4ff53b0ba891e645d0dcae05e6a91044a6de09fe79bdcfa4f15 |
| V307 TransferTail.lean | 2633b1f27e7270ae8f75ee47edd991577728e8075861082fea4fe16433925f32 |
| V307 FREEZE.json | 6d003dfb05a04b9442294a85ad2fafbb853484258fcb1a2d1b829cfbf78cb35b |

## Semantic review (definition-first against the pinned suppliers)

Suppliers read at the pinned hashes: `V282.blk = Ico ⌈x⌉₊ ⌈w x⌉₊`, `V282.f = Λ - 1`,
`V298.ktilde/Dtilde/C0/M0`, `V298.B = Λ * P`, `V298.g n = B n - a (log n + M3)`,
`V298.gPositive`, `V298.progression/dilatedProjected/U/V/R`, `V298.lowerColumn`,
`V298.fullWeighted = Dtilde (fun n => (Λ * P_E E) n)`, `V298.h_E`, `V295.E = ⌊√x⌋₊`,
`V295.Q`, `V295.h = μ * r`, `V295.r = 1/n²`, `V295.R = r - 1`, `V295.a = 1/Z3`,
`V295.scale` (pointwise scalar), `V307.conv_reindex/B_one/tailColumn/vonMangoldt_eq_h_mul_B`,
Mathlib `moebius_mul_log_eq_vonMangoldt : (μ : ArithmeticFunction ℝ) * log = Λ`
(VonMangoldt.lean:130 at Mathlib 8f9d9cff).

ColumnIdentities.lean (P7-C and P9-L items):

- `blockTop = ⌈w x⌉₊ - 1` is the maximal block index (`le_blockTop_of_mem_blk`, no
  positivity needed). `columnReader` is the P7-C definition verbatim; `column` is the
  generic `f`-weighted auxiliary with `columnReader_eq_column := rfl`.
- `Dtilde_mul_eq_columns` (0 < x): exact V307 factor-pair reindexing over `A = blk`,
  bound `N = blockTop`; `0 ∉ blk` uses `pos_of_mem_blk`. Every term retained.
- `reader_eq_columns` (0 < x): `Dtilde f = Dtilde Λ` (zero mean of `ktilde`), `Λ = h * B`,
  then the reindexing. Matches P7-C.
- `dense_eq_fullWeighted` (0 < x): `Λ * P_E = h_E * B`, reindex, then the two
  `sum_subset` steps (columns above `N` vanish; `h_E` vanishes above `E`). Correct for
  `E x > blockTop` as well (empty-block case preserved).
- `sparse_eq_neg_lower` (256 ≤ x, every real w): linear combination of
  `reader_eq_columns`, the split at `E`, `dense_eq_fullWeighted` and the pinned
  `V298.exact_descent_centered` (its 256 ≤ x is the only source of the hypothesis). Matches P7-C.
- `dense_abs_le` (256 ≤ x, w ∈ {2,4}): rewrite to `fullWeighted`, apply the proved
  `V298.fullWeighted_abs_le`. Bounds the assembled dense sum only, as the docstring says.
- Bridges: `columnReader_eq_dilatedProjected_B` (0 < x, 0 < d) via `V295.dilation_mem`;
  `columnReader_eq_zero_of_gt_half` with hypothesis `blockTop / 2 < d` only. I checked the
  strengthening: `s ∈ Icc 1 N`, `d s ∈ blk ⇒ d s ≤ N`; `s = 1` gives `B 1 = 0`, `s ≥ 2`
  gives `2 d ≤ N`, contradicting `N / 2 < d` (ℕ division, both parities). Valid without 0 < x.
- `columnReader_abs_le` (256 ≤ x, w ∈ {2,4}, every d ∈ ℕ): `d = 0` and `d > N` give empty
  columns; otherwise `dilated_B_exact` with both zero moments (`Dtilde_const`,
  `ktilde_log_moment`) leaves `a (V + (M3 - log d) U) + R`. Arithmetic:
  `(C0 (12 + 7 L) + M0 log 4)/√x ≤ 13 C0 (1 + L)/√x` from `M0 log 4 ≤ 2 M0 ≤ C0`. Correct.
- `tail_sum_swap` (no hypothesis), `tailColumn_eq_zero_of_gt_top`, `tailColumn_eq_zero_of_gt_Q`
  (via `V295.lower_support_bounds`), `E_lt_ceil` (1 < x), `tailColumn_one` (1 < x): checked.
- `r_le`, `h_le := μ * r_le M` match P9-L guardrail 4 verbatim; `h - h_le M = μ * (r - r_le M)`.
- `sparse_squareful_tail_abs_le` (256 ≤ x, w ∈ {2,4}): reindex with `conv_reindex`
  (`a = r - r_le M`, `f = μ`, `A = Icc (E+1) N`), `|inner| ≤ (N/b) · 13 C0 (1+L)/√x`
  (card of `Icc 1 (N/b)` and `|μ| ≤ 1`), surviving `b > M = ⌈x^{1/4}⌉₊` carry `1/b²`,
  telescoping `Σ_{b>M} b⁻³ ≤ 1/(2 M²) ≤ 1/(2 √x)` (the auxiliary inequality
  `2 n² ≤ (2n+1)(n+1)` is right), and `N ≤ w x ≤ 4 x`. The constant is
  `4 · 13 / 2 = 26`: **derived, not assumed**.

Renormalization.lean (P8-C and P9-L items):

- `gAF := ⟨V298.gPositive, gPositive_zero⟩` (guardrail 1); `gAF_apply` for `n ≠ 0`;
  `gAF_one = -(a M3)` uses `B 1 = 0`, `log 1 = 0`.
- `h_mul_zetaAF : h * ζ = r` (`μ * ζ = 1`), `h_mul_logAF : h * log = Λ * r` (Mathlib lemma),
  `a_between` from `Z3_gt_one`.
- `gAF_eq`, `residual_convolution`: `h * gAF = Λ - a (Λ * r) - a M3 r` and `Λ * r = Λ + Λ * R`
  gives `(1 - a) Λ - a (Λ * R) - a M3 r`. All `*` are Dirichlet convolutions; `scale` is
  the pinned pointwise scalar. Matches P8-C.
- `reader_renormalized` (0 < x, every w): linear in the reader. Matches P8-C.
- `D_g_split` (256 ≤ x, every w): reindex, split at `E`, dense columns are `V298.R`
  (indices `m ≠ 0` so `gAF = g`), tail swapped to `Σ_s gAF s T_s`, `s = 1` term is
  `-(a M3) Dtilde h` (`tailColumn_one` needs `E x < ⌈x⌉₊`, i.e. x > 1), `s ≥ 2` truncates at
  `Q`. Guardrail 3 respected: 256 ≤ x kept (only x > 1 is consumed; not weakened to 0 < x).
- `dense_g_abs_le` (256 ≤ x, w ∈ {2,4}): `Σ_{d ≤ E} |h d| ≤ E ≤ √x` times `R_abs_le`. Correct.

Recorded deviation (convolution arguments): every `Dtilde` argument that the paper writes
`a * f` appears as `(fun n => (a * f) n)` with `a f : ArithmeticFunction ℝ`
(`Dtilde_mul_eq_columns`, `reader_renormalized`, `D_g_split`); the compiled `#check` output
in `V308Audit.log` prints `fun n => (ArithmeticFunction.vonMangoldt * V295.R) n`, i.e. the
inner product is elaborated at `ArithmeticFunction ℝ` (Dirichlet convolution), exactly the
form of the pinned `V298.fullWeighted`. Confirmed genuine convolutions everywhere the paper
says `a * f`. `Dtilde x w V295.r` and `Dtilde x w V295.h` are plain coerced functions (no
product), as intended.

Docstrings/statements: both module headers and every docstring state "no estimate, no SC1,
no (CI), no RH node moves"; no statement is an estimate on a signed reader. The parent
V305 premise is not touched.

## Build and axiom evidence

Saved evidence inspected: BUILD_RESULT.json status PASS, Lean 4.28.0 (commit 7e01a1bf),
Mathlib 8f9d9cff, three targets exit 0, owned logs empty, 117 constants
(ColumnIdentities 95, Renormalization 22), one record per constant, union
{propext, Classical.choice, Quot.sound}, all 22 endpoints covered, direct dependencies only
pinned suppliers + library.

Fresh rebuild (reran, not reused) from the frozen sources only:
`rh_collab.py run --host claude --session a3ae392c-... --task v308-review --workspace
.build/v308-review --memory-gb 8 --threads 2 -- python3 -B check.py --output .build/v308-review`
(status checked first, slot free). Result PASS in 42 s (13:29:07Z to 13:29:49Z), peak
5.6 GB (ru_maxrss, bytes on darwin). Object hashes identical to FREEZE.json
`source_objects` (ColumnIdentities 17a53255…, Renormalization edaa061e…, V308Audit 81e6f028…);
`V308Audit.log` sha256 1377054d… identical to the frozen log; axiom records identical to the
frozen AXIOM_AUDIT.json (117/117); pinned supplier hashes, V305 BUILD_RECORDS sha
(01cecedf…) and V307 FREEZE sha (6d003dfb…) all re-verified by check.py.
Rebuild evidence: `.build/v308-review/BUILD_RESULT.json` (b2c00a69…),
`AXIOM_AUDIT.json` (9eeba6da…), `wrapper.log` (60e0f9aa…). Slot released (claim None); no
lean/check.py processes remain.

## Non-blocking notes

1. BUILD_RESULT `peak_rss_kb` is ru_maxrss, which is bytes on darwin (5.6e9 = 5.6 GB);
   label only, no impact.
2. `D_g_split` and `sparse_eq_neg_lower` hold for every real width w; the 256 ≤ x of
   `D_g_split` is deliberately stronger than the consumed x > 1 (guardrail 3).
3. `columnReader_abs_le` is a uniform-in-d bound of size `(log x)/√x`; it is not a signed
   estimate and does not address the V305 premise, consistent with the scope.

## Premises that keep an open supplier

None inside the unit. Outside: the V305 `OneSidedProjectedTwoWidthBound` sigma premise,
SC1, (CI) and every RH node remain open; `Dtilde (Λ * R)` and `Dtilde (h * gAF)` are
unbounded here.
