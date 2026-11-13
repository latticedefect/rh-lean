# qi_six_magicW — proposal (registered 2026-11-12, before any computation)

The task: prove `PFLevelK 6` in intake as levels 4 and 5 were proved (`intake/raw/plans_2026-11-11/qi_level_four/`,
`intake/raw/plans_2026-11-12/qi_level_five/`, `RH.QiCheck5.pfLevelK_five`), from a weighted dual certificate. This run
searches for the level-6 certificate. It proves nothing: a certificate counts only when its Lean `lift` field is proved.

## The level-6 form (from the Lean definitions)
`weilFormK x g = weilForm x g + weilFormChi x g`; the prime sum is `Σ_{n ≤ x} Λ(n)(1 + χ₋₄(n)) n^{−1/2} A_g(log n)`. On a
level-6 window (`IsWindow 6`: smooth, even, supported in `[−log 6/2, log 6/2]`) `A_g(log 6) = 0` (sealed
`autocorr_endpoint_zero`) and `Λ(6) = 0`; the inert 3 has weight 0; 2 and 4 have weight `log 2`; the split prime 5 has
weight `Λ(5)(1 + χ₋₄(5)) = 2 log 5` and lies inside the window (`5 < 6`). So on pole-free level-6 windows

`weilFormK 6 g = (1/π) ∫₀^∞ ĝ² K₆`, `K₆(τ) = k(τ) + k_χ(τ) − √2 log 2 cos(τ log 2) − log 2 cos(τ log 4) − (4 log 5/√5) cos(τ log 5)`

(sealed `autocorr_eq_spectral_real`), level 5's kernel `K₅` with the one new term `−(4 log 5/√5) cos(τ log 5)`
(`4 log 5/√5 ≈ 2.879`).

**Shape A** (level 5's `MagicKW5` at level 6): frequencies `s_j > log 6`, coefficients `d_j`, photon coefficient `c` with
`Π = Π_{log 6}` (sealed `photon_reads_pole`, `L = log 6`), and

`F(τ) = (τ² + ¼)² (K₆(τ) + c Π(τ)) + Σ_j d_j cos(τ s_j) ≥ 0` for every `τ > 0`.

**Shape B** (new, registered as a second family): shape A plus unweighted far cosines at the same frequencies,

`F(τ) = (τ² + ¼)² (K₆(τ) + c Π(τ) + Σ_j e_j cos(τ s_j)) + Σ_j d_j cos(τ s_j) ≥ 0`,

which gives `PFLevelK 6` the same way (the `e_j` read `0` against `ĝ²` by the sealed `spectral_cossum_far` applied to `g`
itself, the `d_j` against `ĥ²` as in shape A).

`Π_{log 6}(τ) = 2((1/2) sinh(L/2) cos(τL) + τ cosh(L/2) sin(τL))/(τ² + ¼) = (5 cos(τL) + 14τ sin(τL))/(2√6 (τ² + ¼))`
(`sinh(log 6/2) = 5/(2√6)`, `cosh(log 6/2) = 7/(2√6)`).

**Why the range is longer than level 5's** (an estimate from `k(τ) ≈ log(τ/2π)`, made before the run, not a result):
`K₆` can be negative well beyond `τ = 20`, where the weighted cosines are damped by `(τ² + ¼)²`: at `τ = 6π/log 2 ≈ 27.19`
the two `log 2` cosines are `1` and `cos(τ log 5) ≈ 0.977`, so `K₆ ≈ 2·1.465 + 1.386 − 0.980 − 0.693 − 2.812 ≈ −0.17`.
`K₆` is bounded below by `2(log(τ/2π) − 17/τ) + log 4 − √2 log 2 − log 2 − 4 log 5/√5` (sealed `archKernel_ge_log_sharp`),
which is negative at `τ = 40` and `0.78` at `τ = 60`. So the LP grid runs to 60 and the tail starts at 60.

## Disclosure
Seen before: `2026-11-12_qi_five_magicW` (positive at level 5: LP margins up to 0.844, a sparse 14-frequency certificate
with fine minimum 0.422, `Σ|d| = 677`, `c = −0.152`) and its Lean proof (`RH.QiCheck5.pfLevelK_five`); level 4's
`2026-11-11_qi_four_magicW`; `2026-11-08_dedekind_gaussian_ladder` (the measured level-6 minimum `λK(6) = 0.36647`,
against `λK(5) = 1.1820`); `2026-11-08_dedekind_transfer` (the gap absorption fails from step 6). Nothing of this run has
been computed; the estimate above is by hand from the asymptotic of `k`.

## QUESTION
Is there a level-6 certificate of shape A or B with a positive normalised margin `m = min_τ F(τ)/(τ² + ¼)²`, with
coefficients small enough for a Lean check?

## Method (fixed before the run; level 5's method with the level-6 kernel, photon length, frequencies and range)
* `k`, `k_χ` by mpmath `digamma` (dps 30); `Π` by its closed form; kernel tables in parallel (`multiprocessing`, 4 workers)
  on the LP grid `τ ∈ {0, 0.005, …, 60}` and the fine grid `τ ∈ {0, 0.0005, …, 60}`; the LP-grid table saved under `data/`.
* Shape A (72 LPs, scipy `linprog`, HiGHS, 4 workers): `J ∈ {5, 10, 20, 40, 80, 160}` frequencies `s_j = log 6 + δ j`,
  `δ ∈ {0.025, 0.05, 0.1, 0.2}`, `|d_j| ≤ D`, `D ∈ {10, 100, 1000}`, `|c| ≤ 20`: maximise `m` subject to
  `K₆(τ) + c Π(τ) + Σ_j d_j cos(τ s_j)/(τ² + ¼)² ≥ m` on the LP grid.
* Shape B (72 LPs): the same configurations with `e_j` free subject to `Σ_j |e_j| ≤ 0.25` (so the tail keeps a margin),
  maximise `m` subject to `K₆ + c Π + Σ_j e_j cos(τ s_j) + Σ_j d_j cos(τ s_j)/(τ² + ¼)² ≥ m`.
* Sparse passes, for each shape on its best configuration and on its smallest `J` reaching `m ≥ 0.05`: minimise `Σ|d_j|`
  (shape B: `Σ|d_j| + Σ|e_j|`, with `Σ|e_j| ≤ 0.25` kept) subject to the same constraint with `m ≥ f m*`, at both
  `f = 1/2` and `f = 3/4`.
* Every reported certificate is re-checked on the fine grid (normalised minimum and where; and, reported for the Lean
  design, the minimum of `K₆ + cΠ + Σ e_j cos(τ s_j)` on `[10, 60]` and where), and on `τ ≥ 60` by
  `K_low(60) − |c| Π_b(60) − Σ|e_j| − Σ|d_j|/(60² + ¼)²`, with
  `K_low(τ) = 2(log(τ/2π) − 17/τ) + log 4 − √2 log 2 − log 2 − 4 log 5/√5` (sealed `archKernel_ge_log_sharp`;
  `k_χ = k + π sech(πτ) + log 4`; increasing for `τ ≥ 3`) and `|Π(τ)| ≤ Π_b(τ) = 2(τ cosh(L/2) + ½ sinh(L/2))/(τ² + ¼)`
  (decreasing for `τ ≥ 1`).
* Reported, no verdict: the minimum of `K₆` alone on the fine grid of `[10, 60]` and where (the estimate above).

## Controls (any failure makes the verdict inconclusive)
* `Π` closed form against mpmath `quad` of `∫_{−L}^{L} cosh(u/2) cos(τu) du`, `L = log 6`, at `τ ∈ {0, 0.7, 2.3, 5, 17}`: 1e−20.
* The closed form `(5 cos(τL) + 14τ sin(τL))/(2√6(τ² + ¼))` against the general one at the same points: 1e−25.
* `k(0)` against `−γ − π/2 − 3 log 2 − log π`: 1e−25.
* `k_χ − k = π/cosh(πτ) + log 4` at `τ ∈ {0, 0.5, 1, 3, 10}`: 1e−25.
* The parallel kernel table equals a serial recomputation at 50 random grid points: 1e−14 (float64 storage).
* **The level-6 comb in spectral form** (checks the derivation of `K₆`): for the even window `g(u) = (a² − u²)⁴` on
  `[−a, a]`, `a = log 6/2`, the direct comb `2 Σ_{n ≤ 6} Λ(n)(1 + χ₋₄(n)) n^{−1/2} A_g(log n)` (Gauss–Legendre `A_g`) equals
  `(1/π)∫₀^{200} ĝ² (√2 log 2 cos(τ log 2) + log 2 cos(τ log 4) + (4 log 5/√5) cos(τ log 5))` (Gauss–Legendre `ĝ`,
  400 panels): relative 1e−9; and `A_g(log 6) = 0`.

## HYPOTHESIS
H: some configuration (either shape, LP or sparse) gives a certificate with fine-grid normalised minimum `≥ 0.05` on
`[0, 60]`, the tail bound positive, and `Σ|d_j| ≤ 2000`.

## WHAT WOULD REFUTE IT
R: the LP optimum `m` is `< 0` for every one of the 144 configurations.

## Verdict rule
* positive: H holds and every control passes.
* negative: R holds and every control passes.
* inconclusive: anything else.
A positive gives the data for a Lean proof of `lift` at level 6 (the level-5 checker with `log 6`, `√6`, `log 5`, `√5`
bounds and the new cosine); it is not a proof of `PFLevelK 6`. The Lean work uses shape A if a shape-A certificate
qualifies, shape B otherwise.

## NODES
None in the DAG; the target is a level-6 form of the intake `RH.QiLevelFive.MagicKW5` (context only; no statement edited).
