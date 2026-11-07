# rung_two_magic — proposal (registered 2026-11-07, before any computation)

Tom: "no go try and solve RH now you are ready". The live route's one open statement is
`RH.Stitch.TransferStep.widen_core`. Its first rung, `n = 2`, is closed by one certificate (sealed:
`RH.ZQSwitch.Rung.widen_core_of_rungMagic`):

    RungMagic 2:  K₂(τ) + Σⱼ dⱼ cos(τ sⱼ) + c · Π(τ) ≥ 0   for every τ > 0,   every sⱼ ≥ log 3,

with `K₂(τ) = Kx 2 τ = k(τ) − √2 log 2 · cos(τ log 2)`, `k(τ) = Re ψ(¼ + iτ/2) − log π` (`RH.Thesis.archKernel`), and
`Π(τ) = photonK (log 3) τ = ∫_{−L}^{L} cosh(t/2) cos(τt) dt = 2(½ sinh(L/2) cos(τL) + τ cosh(L/2) sin(τL))/(¼ + τ²)`,
`L = log 3`. Cosines at frequency `≥ log 3` are invisible to level-3 windows (their autocorrelation vanishes there) and `Π`
integrates to `M₀²`, which is 0 on pole-free windows. A certificate with pointwise margin `ε` gives
`weilForm 2 g ≥ ε ‖g‖²` on pole-free level-3 windows (`(1/π)∫₀^∞ ĝ² = ‖g‖²`).

## Disclosure
Nothing of this run has been computed. Seen before: `widen_budget` (2026-11-01): the even photon-free minimum at level 3 is
`λ(3) = 9.451·10⁻⁴`; with the prime weights × 1.01 it is `−5.4·10⁻⁴`. No certificate of this form has been searched for in
this repository (`intake/raw/plans_2026-11-07/zq_switch/NOTES.md`: "No `RungMagic n` certificate is constructed for any `n`").

## QUESTION
Does a finite `RungMagic 2` certificate exist, and what is the largest pointwise margin `ε` a linear-programming search
finds, verified on a grid ten times finer than the one it was solved on?

## Duality (why the margin is bounded)
By LP duality the supremum of `ε` over certificates is the infimum of `(1/π)∫|ĥ|²K₂ / ‖h‖²` over real `h ∈ L²[−a, a]`,
`a = ½ log 3`, with `M₊ M₋ = 0` (`M± = ∫ h e^{±w/2}`): a class that contains the even pole-free windows. So the supremum is
at most `λ(3) = 9.451·10⁻⁴`, and it can be smaller (odd and mixed `h` are included).

## HYPOTHESIS
H: the search finds `ε > 0`, verified on the fine grid, with `ε ≤ 9.451·10⁻⁴`, and non-decreasing as the grids refine;
the control (prime-2 weight × 1.01) gives `ε < 0` at every size.

## WHAT WOULD REFUTE IT
- `ε_LP ≤ 0` at every size: no certificate of this form found at these sizes (a numerical negative: not a proof that none
  exists).
- The control gives `ε > 0` at the finest size: the search does not tell ζ from the perturbed comb at this resolution.
- `ε_LP > 0` but the fine-grid minimum `ε_ver < 0` at the finest size: the solution is a grid artefact.

## Method (fixed before the run)
- `k(τ)` by mpmath `digamma` at 30 digits; `Π` by the closed form above; everything else in float64.
- Variables: `dⱼ` (free) at `sⱼ = log 3 + j·h_s`, `0 ≤ j < J`, `sⱼ ≤ S_max`; `c` (free); `ε`. `dⱼ = dⱼ⁺ − dⱼ⁻`, `dⱼ± ≥ 0`,
  `c = c⁺ − c⁻`. Maximise `ε` subject to
  1. `K₂(τ_k) + Σ dⱼ cos(τ_k sⱼ) + c Π(τ_k) ≥ ε` at `τ_k = k·h_τ`, `0 ≤ τ_k ≤ T`;
  2. the tail: `Σ (dⱼ⁺ + dⱼ⁻) + (c⁺ + c⁻)·P(T) + ε ≤ k(T) − √2 log 2`, with
     `P(T) = 2(½ sinh(L/2) + T cosh(L/2))/(¼ + T²) ≥ |Π(τ)|` for `τ ≥ T`. Since `k` increases (sealed `archKernel_mono`),
     this gives the inequality for every `τ ≥ T`.
  3. `ε ≤ 1` (bounded objective).
  Solver: scipy `linprog`, method `highs`, default tolerances.
- Sizes (h_τ, T, h_s, S_max): S1 = (0.04, 40, 0.1, 8), S2 = (0.02, 60, 0.05, 12), S3 = (0.01, 80, 0.025, 16).
- Verification: `ε_ver` = min of the solved `F(τ) = K₂ + Σ dⱼ cos(τ sⱼ) + c Π` on `[0, T]` at step `h_τ/10`.
- Control: the same three sizes with `√2 log 2` replaced by `1.01·√2 log 2` in `K₂` and in the tail bound.

## Verdict rule
- positive: `ε_ver > 0` at S3 for ζ, and `ε_ver < 0` at S3 for the control.
- negative: `ε_LP ≤ 0` at S1, S2 and S3 for ζ.
- inconclusive: anything else.
A positive is a numerical candidate only. The Lean certificate (rational coefficients, kernel-checked enclosures between
grid points, no `native_decide`) is a separate step with Tom's yes.

## NODES
RH_ZQSwitch_Rung_widen_core_of_rungMagic, RH_Stitch_TransferStep_widen_core, RH_Hammer_WidenTwoTail_K2_tail (context only;
no statement edited).
