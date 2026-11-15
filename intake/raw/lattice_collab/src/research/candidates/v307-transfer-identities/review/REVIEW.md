# V307 "exact transfer identities" — independent non-author review

Reviewer: fresh `rh:reviewer` subagent (Claude, root session a3ae392c-6f20-483a-90bf-fe50c31b6c1b), 2026-11-09. Not the author (the unit was authored by a separate `rh:formalizer` agent). Task packet: `lattice-graph/research/rh-coordination/plugin-runtime/tasks/v307-review.json`.

## Verdict

**PASS at the stated scope**: four structural Lean modules recording exact finite identities over the pinned V282/V295/V298 objects. No estimate, no (CI), no SC1 and no RH node is claimed or implied by any statement or docstring; `parityDeficit_bounds` is pointwise only and the docstring says so. The (CI) estimate and the V305 premise `OneSidedProjectedTwoWidthBound sigma` remain open; this unit supplies no estimate toward them.

## Hashes reconciled (sha256, on disk = FREEZE.json = packet)

- FREEZE.json `6d003dfb05a04b9442294a85ad2fafbb853484258fcb1a2d1b829cfbf78cb35b`
- TransferTail.lean `2633b1f27e7270ae…` ; KernelDilation.lean `9943cdc66db6f4ca…` ; MomentTransfer.lean `562d5780e499b15b…` ; ParityDifference.lean `fcdc3cf2c8a8873d…` ; V307Audit.lean `6135ce6510ff01bd…` ; check.py `57e6ca7371828085…` ; INPUTS.json `37aa457912f03f48…`
- evidence/BUILD_RESULT.json `a53fda21…`, evidence/AXIOM_AUDIT.json `bb660d63…`, evidence/V307Audit.log `76fa1e81…`, four owned-module logs empty (`e3b0c442…`).
- Pinned suppliers: the 12 entries of `check.py` PINS matched FREEZE.json `pinned_suppliers` and were re-verified by the rerun (`pinned_suppliers` equal), plus the 42-module V305 chain (`BUILD_RECORDS.json` `01cecedf…`).

## Semantic review (definition-first against pinned sources)

Pinned objects resolved: `V282.blk x w = Ico ⌈x⌉₊ ⌈w*x⌉₊` (WindowLPFindings:36), `V282.kW` (:44), `V282.mem_blk`/`pos_of_mem_blk` (:54/:57); `V295.E x = ⌊√x⌋₊`, `V295.Q x w = ⌈w*x/(E x+1)⌉₊ - 1`, `lower_support_bounds` (FullConvolutionSupport:11/12/31); `V295.h = μ * r`, `P = (μ ⬝ r) * ζ`, `r n = 1/n²`, `muAF` (FullConvolutionArithmetic:16–37); `h_mul_P` (Renewal:30); `P_eq_prime_product` (Product:43); `h_eq_square_sum`/`square_sum_eq_product` (RenewalBound:127/141); `dilation_mem` (Kernel:53); `V298.logMean`, `b`, `ktilde = kW - b·(log n - logMean)`, `Dtilde` (ProjectedReader:15–28); `h_E`, `P_E = h_E * P`, `tail_E = P_E - 1` (ProjectedArithmetic:8–41); `B = Λ * P`, `lambda_P_E_eq_h_E_B` (ArithmeticPrefix:13/49); `lowerColumn`, `tail_reindex` (ProjectedDescent:13/21).

TransferTail
- `conv_reindex` (TransferTail.lean:31): general factor-pair reindexing over any finite `A ∌ 0` bounded by `N`; every term retained; correct.
- `P_pos` (:80), `B_one` (:90), `B_pos` (:96): match P1_OMEGA_EXACT.md §8 (`B_pos` for `2 ≤ s`); `B_pos` uses a prime divisor and `vonMangoldt_apply_prime`, as planned.
- `tailColumn` (:117): `Σ_{d ∈ Ico (E x+1) ⌈w x⌉₊, s*d ∈ blk} h d · ktilde x w (s d)`. §8 writes `Ioc (E x) ⌈w x⌉₊` with `d*s`. The two index sets agree on every term: `d = ⌈w x⌉₊` with `s ≥ 1` gives `s d ≥ w x`, so `s d ∉ blk`, and `s = 0` gives `0 ∉ blk` for `x > 0`; `s*d` vs `d*s` is guardrail G4. The Lean form matches `V298.lowerColumn`'s index set exactly. Harmless, noted only.
- `lowerColumn_sum_eq_neg_tail` (:136): hypotheses `0 < x`, `1 ≤ E x` are exactly those of the pinned `V298.tail_reindex`; `w` is free. Proof route checked: `tail_reindex` ← `Λ * tail_E = B * (h_E - h)` (from `lambda_P_E_eq_h_E_B` and `Λ = h * B`, itself from `h * P = 1`) → `conv_reindex` with `g = ktilde` → inner sum: `h_E - h` vanishes for `d ≤ E`, equals `-h` for `d > E` → range: `s = 1` dropped by `B 1 = 0`, `s > Q` dropped by `lower_support_bounds`. All quantifiers correct; identity between finite sums; no estimate.

KernelDilation
- `halfMass`/`invMass` (:27/:30) are the two sums of `V282.kW` (`kW_eq_mass` is `rfl`). `c = H/(√s·H_y)`, `rho = A/s - c·A_y`, `etaCoeff = c·b_y - b`, `kappa = b(mu - log s) - c·b_y·mu_y` (:33–45) match CODEX_RESULT_P3C.md symbol-for-symbol with `y = x/s`.
- `ktilde_mul` (:76): I re-derived the identity by hand (`√(sn)H/(sn) = c·√n·H_y/n`, log split `log(sn) = log s + log n`); correct. Hypotheses `0 < x`, `0 < s`, `0 < n`, nonempty child block (only to give `H_y ≠ 0`). No `256 ≤ x/s`, no nonzero variance (`b` is total via `0/0 = 0`). Pointwise in `n`; no membership of `s n` in the parent block is needed. Matches P3C and the Antigravity review item 3.

MomentTransfer
- `mem_scaled_blk` (:27) without `0 < y`: legitimate strengthening — it is `V295.dilation_mem hr` plus `w*y/r = w*(y/r)`, and `dilation_mem` has no hypothesis on `x`. Correct for all real `y, w`.
- `moments` (:66) and `transfer` (:73) match P4C's `V_f(y)` and `R_r` component-wise. `moments` over `ArithmeticFunction ℝ` makes `a * f` Mathlib's Dirichlet convolution, which is what the plan writes; `V295.h`, `V295.P`, `parityDeficit` are all `ArithmeticFunction ℝ`, so the intended instances apply.
- `moments_convolution` (:156) without `1 < w`: legitimate strengthening. The proof goes through the general `conv_reindex` with `N = ⌈w y⌉₊ - 1`; when `⌈w y⌉₊ = 0` both `Icc 1 0` and `blk` are empty. All `r` from 1 to `⌈w y⌉₊ - 1` retained; `0 < y` used only for `log(r d) = log r + log d` with `d > 0`. (N1) of P4C, exact.
- `Dtilde_eq_dot_moments` (:181): `ℓ_y = (A_y, -H_y, -b_y, b_y·mu_y)` as in P4C; the `√n/n = 1/√n` reconciliation is via `term_split`. Bridge 1 of the Antigravity review, delivered.
- `moments_one_of_one_lt` (:195): `1 ∉ blk y w` for `1 < y`; bridge 2, delivered.

ParityDifference
- `eta n = muAF (radical n) · (radical n / n)²` (:25) matches P5C(b). Mathlib `radical 0 = 1` (G1): every theorem on `eta`/`parityDeficit` carries `n ≠ 0` (`h_eq_eta_mul_P` :66, `eta_abs_le_one` :72, `parityDeficit_eq` :84, `parityDeficit_bounds` :89). `radical_eq_prod` (:37) holds for all `n` and goes through `primeFactors_eq_natPrimeFactors` (G3).
- `parityDeficit := V295.P - V295.h : ArithmeticFunction ℝ` (:30) (G2); `h = eta·P` checked prime-by-prime: `(-1)·p²·(1 - 1/p²) = 1 - p²` (`prod_factor_identity` :54) against `h n = (1/n²)∏(1 - p²)` from the pinned product lemmas. `0 ≤ F ≤ 2P` from `|eta| ≤ 1`, `P > 0`. Pointwise only, as the docstring states.

Guardrails G1–G5: all applied (G5: `TransferTail` imports exactly `ProjectedDescent`, `ProjectedArithmeticPrefix`; `E x = ⌊√x⌋₊` only; no whole-block `U`). The three recorded deviations are strengthenings or the plan's own typing; none weakens or alters a claim.

Docstrings/statements: none claims an estimate, SC1, (CI) or RH. "Exact (CI) transfer identity" (TransferTail.lean:132) names the identity used in the (CI) analysis and states "it supplies no estimate"; acceptable.

## Build and axiom reproduction (rerun, not reused)

Command (through the shared wrapper, slot checked free first, no claim cleared):
`python3 -B tools/rh_collab/rh_collab.py run --host claude --session a3ae392c-6f20-483a-90bf-fe50c31b6c1b --task v307-review --workspace /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v307-review --memory-gb 8 --threads 2 -- python3 -B <frozen check.py> --output /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v307-review`

Result (`.build/v307-review/BUILD_RESULT.json` `e77d20f1…`, `AXIOM_AUDIT.json` `2e83cdeb…`, `wrapper.log`): status PASS, exit 0; Lean 4.28.0 native binary `2974847f…`, Mathlib `8f9d9cff…`, V305 chain re-verified; default limits; no lake/network.
- Object hashes identical to FREEZE.json `source_objects` for all five modules (TransferTail `fb07f313…`, KernelDilation `e40749f2…`, MomentTransfer `24c85a68…`, ParityDifference `5b8bf9e2…`, V307Audit `08e982a1…`).
- `V307Audit.log` byte-identical to the frozen one (`76fa1e81…`); 92 constants, one record each, module counts 31/16/32/13; axiom records identical to the frozen AXIOM_AUDIT; union `{propext, Classical.choice, Quot.sound}`; every one of the 31 endpoints present. Four owned-module logs empty.
- Direct dependencies only Mathlib/Init/Batteries and the 12 pinned supplier modules.
- Peak RSS 5.51 GB (budget 8 GB), wrapper peak 0.92 GB sampled; 2 threads.
- Termination: wrapper finished (`returncode 0`), `rh_collab.py status` shows `claim: null`; no live lean/check.py processes.

## Open suppliers / premises

None inside this unit: every theorem is unconditional over the pinned definitions. The parent obligation (V305 `OneSidedProjectedTwoWidthBound sigma`) and the (CI) estimate stay open; nothing here advances a signed bound.

## Impact

Integrate as `lean_verified` at the structural scope above (root decides). Successor task is not started by this review.
