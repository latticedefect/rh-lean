# qi_six_budget — proposal (registered 2026-11-16, before any computation)

Tom: "Go to Z2 first", "Here" (certify level 6 of the `ℚ(i)` ladder; the sealed `RH.QiCriterion.riemannHypothesis_of_pfLevelK_ge_four`
has `PFLevelK n`, `n ≥ 6`, as its only open input, levels `≤ 5` being kernel-checked in intake).

## Earlier runs (read 2026-11-16)
* `2026-11-12_qi_six_magicW` (INCONCLUSIVE; 143 of 144 LPs solved, all `m < 0`): best shape B `m = −0.0816` (`J = 160`), margins rising
  with `J` (`−0.151, −0.122, −0.082` at `J = 40, 80, 160`). The dip of `K₆` at `τ ≈ 27.29` (`−0.2155`) binds in every LP, and in every
  shape-B LP the unweighted far-cosine budget `Σ|e_j|` sits at its cap `0.25`, set so the tail bound at `τ ≥ 60` (`Klow(60) = 0.78`)
  stays positive.
* `2026-11-12_qi_five_magicW` (positive, level 5); `2026-11-08_dedekind_gaussian_ladder` (`λK(6) = 0.36647`).
This run changes only the cap and the tail start: the cap is the binding constraint, and `Klow(T) = 2(log(T/2π) − 17/T) + log 4 −
√2 log 2 − log 2 − 4 log 5/√5` grows like `2 log T` (`0.78, 2.94, 5.06` at `T = 60, 150, 400`).

## Objects (as `qi_six_magicW`, unchanged unless listed)
* `K₆`, `Π = Π_{log 6}`, frequencies `s_j = log 6 + δ j`, the LP grid step `0.005`, the fine grid step `0.0005`, the kernel tables
  and controls of `compute/sage/qi_six_magicW/qi_six_magicW.py` (imported, not copied).
* Shape B only: `F(τ) = (τ² + ¼)²(K₆ + cΠ + Σ e_j cos(τ s_j)) + Σ d_j cos(τ s_j)`, normalised margin `m = min F/(τ² + ¼)²` on
  `[0, T]`; `|d_j| ≤ D`, `|c| ≤ 20`, `Σ|e_j| ≤ E`.
* Budget and tail pairs `(E, T) ∈ {(0.5, 60), (1.5, 120), (2.5, 200), (4, 400)}`; `J ∈ {160, 320}`; `δ ∈ {0.05, 0.1}`; `D = 1000`:
  16 LPs. Tail bound at `T` as before: `Klow(T) − |c| Π̄(T) − Σ|e| − Σ|d|/(T² + ¼)²`.
* LP grid: step `0.005` on `[0, 60]`, `0.02` beyond (memory; written before the run); the fine grid `0.0005` rechecks every certificate.
* For every LP with `m > 0`: the sparse pass of the earlier run (minimise `Σ|d| + Σ|e|` at `f m`, `f ∈ {½, ¾}`).

## Hypotheses and decision rules
* **H (a certificate exists):** some LP or sparse certificate with fine-grid minimum `> 0` on `[0, T]` and tail `> 0`.
* **H_lean (reported, no verdict):** some certificate with fine-grid minimum `≥ 0.02`, tail `> 0`, `Σ|d| ≤ 2000`.
* **R (refutes):** every LP `m < 0`.
* VERDICT: positive if H and controls pass; negative if R and controls pass; else inconclusive. Registered expectation: the margin
  rises with `E` (the binding cap); positive at `E ≥ 1.5` uncertain.

## Controls
The earlier run's controls (`Pi_quad`, `Pi_closed6`, `k0_closed`, `kernel_identity`, `parallel_vs_serial`, `comb_spectral`,
`A_g(log 6) = 0`), recomputed on this run's tables to `T = 400`; and **C_rep**: the configuration `(E, T) = (0.25, 60)`, `J = 160`,
`δ = 0.05`, `D = 1000` reproduces the earlier run's `m = −0.0816` to `10⁻³`.
