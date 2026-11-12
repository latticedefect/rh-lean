# qi_four_magic — proposal (registered 2026-11-11, before any computation)

Tom: "PFLevelK 4", "try a few more shots … we should have a few good guesses with lean". The intake door
`RH.QiLevelFour.pfLevelK_four_of_magic` (`intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean`, standard axioms) proves
`PFLevelK 4` from a `MagicK` certificate: frequencies `s_j > log 4`, coefficients `d_j`, a photon coefficient `c`, with

`K(τ) + Σ_j d_j cos(τ s_j) + c Π(τ) ≥ 0` for every `τ > 0`,

`K(τ) = k(τ) + k_χ(τ) − √2 log 2 · cos(τ log 2)`, `k(τ) = Re ψ(¼ + iτ/2) − log π`, `k_χ(τ) = Re ψ(¾ + iτ/2) + log 4 − log π`,
`Π(τ) = ∫_{−log 4}^{log 4} cosh(t/2) cos(τt) dt = 2((1/2) sinh(L/2) cos(τL) + τ cosh(L/2) sin(τL))/(τ² + ¼)`, `L = log 4`.
This run searches for such a certificate. It proves nothing: a certificate counts only when the Lean `lift` field is proved.

## Disclosure
Nothing of this run has been computed. Seen before: `compute/receipts/2026-11-07_rung_two_magic` (NEG: finite-cosine certificates
for `ζ`'s level 3, margin capped by `ζ`'s `λ(3) ≈ 10⁻³`); `2026-11-08_dedekind_gaussian_ladder` (the `ℚ(i)` pole-free minimum
`λK(4) = 1.44`, which by weak duality caps any certificate's uniform margin `m` only through `m · ‖g‖²`-type pairings, not
pointwise). By hand (not computed): the photon term alone, `c ≈ 2.4`, leaves a deficit of about `1.4` on `τ ∈ [2, 3.7]`.

## QUESTION
Is there a certificate of this shape with uniform margin `K + Σ d_j cos(τ s_j) + c Π ≥ m > 0` on `τ ≥ 0`, with few frequencies
and small coefficients?

## Method (fixed before the run)
* `k`, `k_χ` by mpmath `digamma` (dps 30); `Π` by the closed form above.
* Frequencies on a fixed grid `s_j = log 4 + 0.05 j`, `j = 1 … J`, `J ∈ {10, 20, 40, 80}`; coefficients bounded `|d_j| ≤ 5`,
  `|c| ≤ 10`.
* LP (scipy `linprog`, HiGHS): maximise `m` subject to the inequality at `τ ∈ {0, 0.01, …, 60}`.
* The optimal certificate of each `J` is re-checked on `τ ∈ [0, 60]` at step `0.0005` (reported: fine-grid minimum), and on
  `τ ≥ 60` by the bound `K(τ) ≥ 2(log(τ/2π) − 17/τ) + π sech(πτ) + log 4 − √2 log 2` (sealed
  `archKernel_ge_log_sharp`, and `k_χ = k + π sech(πτ) + log 4`, intake `archKernelChi_sub_archKernel`) against
  `Σ|d_j| + |c| · sup_{τ ≥ 60} |Π(τ)|`, with `|Π(τ)| ≤ 2(τ cosh(L/2) + ½ sinh(L/2))/(τ² + ¼)`.

## Controls (any failure makes the verdict inconclusive)
* `Π` closed form against mpmath `quad` at `τ ∈ {0, 0.7, 2.3, 5, 17}`: agreement to 1e−20.
* `k(0)` against the closed form `−γ − π/2 − 3 log 2 − log π`: 1e−25.
* `k_χ(τ) − k(τ) = π/cosh(πτ) + log 4` at `τ ∈ {0, 0.5, 1, 3, 10}`: 1e−25.

## HYPOTHESIS
H: some `J ≤ 40` gives a certificate whose fine-grid minimum is `≥ 0.05` and whose tail bound holds for `τ ≥ 60`.

## WHAT WOULD REFUTE IT
R: the LP optimum `m` is `< 0` at `J = 80`: no certificate of this shape with these coefficient bounds.

## Verdict rule
* positive: H holds and every control passes.
* negative: R holds and every control passes.
* inconclusive: anything else.
A positive gives the data for a Lean proof of `lift` (grid plus monotonicity of `k`, sealed `archKernel_mono`, and the sealed
enclosures); it is not a proof of `PFLevelK 4`.

## NODES
None in the DAG; the target is the intake `RH.QiLevelFour.MagicK` (context only; no statement edited).
