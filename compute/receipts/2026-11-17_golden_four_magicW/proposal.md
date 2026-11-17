# golden_four_magicW — proposal (registered 2026-11-17, before any computation)

Tom: "okay now how do we prove the levels", then "Yes, level 4" (to "Register a certificate search for the golden
level 4?"). The run searches for a weighted dual certificate for the golden form at level 4, the shape that proved
`PFLevelK 4` for `ℚ(i)`. It proves nothing: a certificate counts only when its inequality is proved in Lean and a door
applies it.

## The door (read in Lean)
* Intake `RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_ge_three_levels`: `PFLevelG n` for every integer
  `n ≥ 3` gives Mathlib's `RiemannHypothesis`. `pfLevelG_mono`: `PFLevelG 4` gives `PFLevelG 3`.
* The form at level 4 has no prime term. Sealed, for the earlier definition of the same form:
  `RH.ZQSwitch.GoldenRH.goldenComb_eq_zero` and `goldenWeilForm_le_four` (`Vendor/Whole/Nov07/GoldenRH.lean`): for
  `1 < x ≤ 4`, `goldenWeilForm x g = 2 M₀² + (1/π) ∫₀^∞ ĝ² (2k + log 5)`, `k = archKernel`. Intake, for `weilFormG`:
  `weilFormG_lt_four_pf`, for `x < 4` only.
* The model: intake `RH.QiLevelFour.pfLevelK_four_of_magicW`
  (`intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean`, read: the structure `MagicKW` and the proof's steps): a
  certificate `(τ² + ¼)² (K(τ) + c Π_{log 4}(τ)) + Σ_j d_j cos(τ s_j) ≥ 0` on `τ > 0`, `s_j > log 4`, gives `PFLevelK 4`,
  through the sealed `exists_Qpre`, `cosTransform_Q` (a pole-free window is `h/4 − h″`, so `ĝ = (τ² + ¼) ĥ`),
  `photon_reads_pole` and `spectral_cossum_far`. That proof uses the kernel `K` only through `QK g = (1/π) ∫ ĝ² K`.
* **Not written:** the golden door `PFLevelG 4` from such a certificate. It needs (a) `weilFormG 4 g = (1/π) ∫ ĝ² K_G`
  on level-4 windows of zero pole moment (the `x < 4` lemma carried to the edge by the sealed
  `RH.Stitch.B2.autocorr_endpoint_zero`, or an identification of `weilFormG` with the sealed `goldenWeilForm`), and
  (b) the proof of `pfLevelK_four_of_magicW` with `K_G` in place of `K`. Neither is tested here.

## Objects (fixed before the run)
* `K_G(τ) = 2 k(τ) + log 5`, `k(τ) = Re ψ(¼ + iτ/2) − log π`.
* `Π(τ) = Π_{log 4}(τ) = ∫_{−L}^{L} cosh(u/2) cos(τu) du`, `L = log 4`; closed form
  `2 (½ sinh(L/2) cos(τL) + τ cosh(L/2) sin(τL)) / (τ² + ¼)`.
* A certificate: frequencies `s_j > log 4`, coefficients `d_j`, a photon coefficient `c`, with
  `F(τ) = (τ² + ¼)² (K_G(τ) + c Π(τ)) + Σ_j d_j cos(τ s_j) ≥ 0` for every `τ > 0`.
  Normalised margin `m = inf_τ F(τ)/(τ² + ¼)²`.

## Disclosure
Seen before this registration:
* `2026-11-11_qi_four_magicW` (proposal, results, run notes and script read end to end in this pass): for `ℚ(i)` at
  level 4, LP margins up to `1.415` against the measured minimum `1.44`; sparse certificate with 7 frequencies,
  `Σ|d| = 322`, `c = −2.775`, fine-grid minimum `0.708`, tail `3.08`. `2026-11-11_qi_four_magic` (results read): the
  unweighted shape, inconclusive (coefficients at their bounds, tail not covered).
* `intake/raw/plans_2026-11-11/qi_level_four/NOTES.md` (read whole): that certificate was proved in Lean with 496
  pieces by `decide +kernel`; its tightest piece is near `τ = 0.12`, where the cosine terms cancel to `F(0) = 0.044`.
* The golden minimum at level 4: `1.30077` (`2026-11-07_golden_arch_ground`, `2026-11-07_golden_comb`,
  `2026-11-16_golden_low_levels`, `2026-11-17_golden_ladder`; the first two and `2026-11-07_golden_split` opened in
  this pass). A certificate with normalised margin `m` gives the form `≥ m ‖g‖²` on windows of zero pole moment, so
  `m ≤ 1.30077` up to the grid.
* `K_G − K = log(5/4) − π sech(πτ) + √2 log 2 cos(τ log 2)` is negative near `τ = 0`, so the `ℚ(i)` certificate does not
  transfer by comparison.
* By hand: the kernel differs from `ℚ(i)`'s by a bounded, smooth term and the measured minima are close (`1.30`
  against `1.44`), so I expect the same search to succeed with margins up to about `1.28` and a sparse certificate of
  similar size.
Earlier runs of the idea (a dual certificate at a level), by receipt; index rows read, receipts not opened unless listed
above: `2026-11-07_rung_two_magic` (`ζ`, level 2 to 3, negative), `2026-11-08_level_three_block`,
`2026-11-08_thesis_band_rerun`, `2026-11-08_magic_transport_untapered` (negative), `2026-11-12_odd_prime_two_cert`,
`2026-11-12_qi_five_magicW` (positive), `2026-11-12_qi_six_magicW`, `2026-11-16_qi_six_budget`,
`2026-11-16_qi_six_shrink`. No certificate search for the golden form is in `compute/INDEX.md` or under `intake/`
(searched by "golden", "chi5", "magic", "certificate"; the index rows of 2026-11-07 with empty question fields were
opened this time).
Not seen: any LP result for `K_G`.

## QUESTION
Is there a weighted dual certificate for the golden form at level 4 (kernel `K_G = 2k + log 5`, photon `Π_{log 4}`,
frequencies above `log 4`) with a positive normalised margin and coefficients small enough for a Lean check?

## Method (fixed before the run; that of `qi_four_magicW`, with `K_G` for `K`)
* `k` by mpmath `digamma` (dps 30); `Π` by its closed form; kernel tables computed in parallel (14 workers) on the LP
  grid `τ ∈ {0, 0.005, …, 40}` and the fine grid `τ ∈ {0, 0.0005, …, 40}`.
* Configurations: `J ∈ {5, 10, 20, 40, 80, 160}` frequencies `s_j = log 4 + δ j`, `δ ∈ {0.025, 0.05, 0.1, 0.2}`,
  `|d_j| ≤ D`, `D ∈ {10, 100, 1000}`, `|c| ≤ 20`: 72 LPs (scipy `linprog`, HiGHS): maximise `m` subject to
  `K_G(τ) + c Π(τ) + Σ_j d_j cos(τ s_j)/(τ² + ¼)² ≥ m` on the LP grid.
* A sparse pass on the configuration of largest `m` and on the smallest `J` reaching `m ≥ 0.05`: minimise `Σ|d_j|`
  subject to the same constraint with `m ≥ m*/2`.
* Every reported certificate is re-checked on the fine grid (normalised minimum and where), and on `τ ≥ 40` by
  `K_low(40) − |c| Π_b(40) − Σ|d_j|/(40² + ¼)²`, with `K_low(τ) = 2 (log(τ/2π) − 17/τ) + log 5` (sealed
  `archKernel_ge_log_sharp`, `τ ≥ 3`; increasing) and `|Π(τ)| ≤ Π_b(τ) = 2 (τ cosh(L/2) + ½ sinh(L/2))/(τ² + ¼)`
  (decreasing for `τ ≥ 1`).

## Controls (any failure makes the verdict inconclusive)
* C1: `Π` closed form against mpmath `quad` at `τ ∈ {0, 0.7, 2.3, 5, 17}`: `10⁻²⁰`.
* C2: `k(0)` against `−γ − π/2 − 3 log 2 − log π`: `10⁻²⁵`.
* C3: the parallel kernel table (stored as float64) equals a serial dps-30 recomputation at 50 random fine-grid points:
  `10⁻¹⁴`.
* C4 (the measured minimum bounds every margin): every certificate's fine-grid normalised minimum is `≤ 1.30077 + 10⁻³`.
* C5 (the same code finds the known certificate): with `ℚ(i)`'s kernel `K = 2k + π sech(πτ) + log 4 − √2 log 2 cos(τ log 2)`
  the configuration `J = 160, δ = 0.025, D = 1000` returns LP `m = 1.4153` to `10⁻³` (`2026-11-11_qi_four_magicW`).

## HYPOTHESIS
H: some configuration gives a certificate with fine-grid normalised minimum `≥ 0.05` on `[0, 40]`, the tail bound
positive, and `Σ|d_j| ≤ 1000`.

## WHAT WOULD REFUTE IT
R: the LP optimum `m` is `< 0` for every one of the 72 configurations.

## Verdict rule
Positive if H holds and every control passes; negative if R holds and every control passes; inconclusive otherwise.
Reported with no verdict: every configuration's `m`, `c`, `Σ|d|`, fine-grid minimum and tail; the sparse certificates
with their frequencies and coefficients (stored in `data/`); `F(0)` of each sparse certificate.

## What the run does not show
* The checks are floating-point on a grid and a tail bound: not a proof of the inequality. A positive gives the data
  for a Lean proof on the `ℚ(i)` level-4 template (rationalise, partition `[0, 20]`, `decide +kernel` per piece).
* `PFLevelG 4` also needs the golden door from a certificate, which is not written.
* One level. The door needs every integer level `n ≥ 3`; that is the Riemann hypothesis for `ζ` and for `L(·, χ₅)`
  together.

## NODES
None in the DAG (context: intake `RH.Bootstrap.GoldenChain.PFLevelG`; sealed `RH.ZQSwitch.GoldenRH.goldenWeilForm_le_four`).

Nothing computed; no generator yet.
