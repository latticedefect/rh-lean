# dedekind_transfer — proposal (registered 2026-11-08, before any computation)

Tom: "Yes, test transfer" (after `dedekind_gaussian_ladder`: test `widen_budget`'s transfer inequalities on the `ℚ(i)` ladder).
The `ℚ(i)` route (intake `dedekind_gaussian/`) needs its own `widen_core`: `PFLevelK n ⇒ PFLevelK (n + 1)`. `widen_budget`
(2026-11-01, NEG) registered two uniform matrix inequalities that would each give the step and refuted both for `ζ` at every
converged `n`. This run tests the same inequalities, computed the same way, for the `ℚ(i)` form.

## Objects
`widen_budget.py`'s `_task` objects with the `ℚ(i)` form in place of `ζ`'s, nothing else changed: at level `x`,
`A0K_x = Arch_x + ArchChi_x + Σ_{m<x} (1 + χ₋₄(m)) Pr_{x,m}`, with `ArchChi_x` = `dedekind_gaussian.arch_chi_mats` way (i) (the `w`-space
`L(·, χ₋₄)` archimedean term, checked against way (ii) to 1e−99 in `dedekind_gaussian_ladder`), `Pr_{x,m}`, `G_x`, `c_x`, `Π_n` (the
`L²`-best pole-free level-`n` approximant) exactly as in `widen_budget`. For the step `n → n + 1`:
`λK(n)`, `λK(n+1)`; `g₀` the level-`(n+1)` minimiser; `E_arch` (arch + archχ), `E_old` (`m < n`), `E_new` (`m = n`, weight `1 + χ₋₄(n)`:
zero when `n` is not a prime power or is an odd power of an inert prime), `Δ_arch`, `Δ_old`, `ρ_n = −E_new/Δ_arch`, `κ_n`, the exact
identity `λK(n+1) = W_n(h) + Δ_arch + Δ_old + E_new` (residual reported), and:
* **K2**: `λ_min(A0K_{n+1} − PᵀA0K_n P)` on `V_{n+1}` against `G_{n+1}` (`≥ 0` ⇒ the step from `PFLevelK n`).
* **K3**: `λ_min(A0K_{n+1} − Pᵀ(A0K_n − λK(n) G_n)P)` on `V_{n+1}` (`≥ 0` ⇒ `λK(n+1) ≥ 0`: the widening deficit absorbed by level `n`'s gap).
* K4 (descriptive): `R(n+1) = cᵀA0K⁻¹c` and the number of negative eigenvalues of `A0K_{n+1}`.
Steps `n = 2, …, 11` (levels 2 … 12). `(J, dps) ∈ {(80, 150), (60, 150), (80, 100)}`, Gauss–Legendre `N = 300`, cache `polys 80` (regenerated).

## Disclosure
Nothing of this run has been computed. Seen before: `widen_budget` (`ζ`): K2 and K3 refuted at every converged `n` (2 … 20, 37), as its
prediction E2 said (the cross term `2B(Πg, g − Πg)` is linear in the annulus part of `g`, the form is nonlocal, so `D_n` is indefinite with
a negative part far larger than `λ(n)`). `dedekind_gaussian_ladder`: `λK = 1.5075, 1.4407, 1.1820, 0.36647, 0.092379, 0.021591, 5.46e−3,
1.78e−3, 6.47e−4, 1.72e−4` at `x = 3 … 12` (`λK(2)` not computed). Expectation before the run: E2's argument does not depend on the
size of `λ`, so K2 is expected refuted for `ℚ(i)` too; K3 subtracts `λK(n) ‖Πg‖²`, which is `O(1)` at small `n` for `ℚ(i)` (about 1e−4
to 1e−26 for `ζ`), so K3 is the candidate that can differ, at small `n` if anywhere.

## QUESTION
Does K2 or K3 hold for the `ℚ(i)` form at every converged step over a range of at least three consecutive steps in `n = 2 … 11`?

## HYPOTHESIS
H: K3 holds (`λ_min ≥ 0`, sign decided) at every step where it is converged, over at least three consecutive converged steps.

## WHAT WOULD REFUTE IT
K3 refuted (`λ_min < 0`, sign decided) at a converged step. If K2 and K3 are both refuted at converged steps, the result is negative.

## Convergence (the `ℚ(i)` quantities only)
A quantity counts at `n` where `J = 60` vs `80` (dps 150) and dps 100 vs 150 (`J = 80`) agree to relative 5e−4; a sign counts where
`|value| > 10×` the larger disagreement (`widen_budget`'s rule). A candidate is tested at `n` where its `λ_min` counts (converged or
sign decided). `ζ`'s convergence plays no part.

## Controls (any failure makes the verdict inconclusive)
* `ζ` reproduction: the same task with the `χ` terms off (`mode Z`) at `n = 2, 3, 4`, `J = 80`, dps 150 reproduces `widen_budget`'s
  `K2_min`, `K3_min`, `λ(n)`, `λ(n+1)` (`data/widen_budget.jsonl`, `J = 80`, dps 150) to relative 1e−20.
* In every `ℚ(i)` row: `|E_lit|`, the split and identity residuals, the pole moments of `g₀` and `h`, and `|‖g₀‖² − 1|` below 1e−40.
* `λK(n+1)` at `J = 80`, dps 150 reproduces `dedekind_gaussian_ladder` at `x = 3 … 12` to relative 1e−20.

## Verdict rule
positive: H holds, or K2 holds at every converged step over at least three consecutive converged steps; and every control passes.
negative: K2 and K3 are each refuted at some converged step, and every control passes.
inconclusive: anything else.
A positive is a numerical candidate for the `ℚ(i)` step at finitely many levels, not a proof of it; the door from `PFLevelK` at every level
to `ζ_{ℚ(i)}` zero-free is not built, and RH for `ζ_{ℚ(i)}` is stronger than RH.

## NODES
RH_Stitch_TransferStep_widen_core, RH_Stitch_TransferStep_widen_core_iff, RH_Stitch_B2_autocorr_endpoint_zero (context only; no
statement edited).
