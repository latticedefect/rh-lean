# qi_five_magicW — proposal (registered 2026-11-12, before any computation)

Tom: "can you set something to prove level 5 might as well get the certificate". The level-4 proof
(`intake/raw/plans_2026-11-11/qi_level_four/`, `RH.QiCheck.pfLevelK_four`) used a weighted dual certificate found by
`compute/receipts/2026-11-11_qi_four_magicW`. This run searches for the level-5 certificate of the same shape. It proves
nothing: a certificate counts only when its Lean `lift` field is proved.

## The level-5 form (from the Lean definitions)
`weilFormK x g = weilForm x g + weilFormChi x g` (`dedekind_gaussian/DedekindGaussian.lean`); the prime sum is
`Σ_{n ≤ x} Λ(n)(1 + χ₋₄(n)) n^{−1/2} A_g(log n)`. A level-5 window (`IsWindow 5`: smooth, even, supported in
`[−log 5/2, log 5/2]`) has `A_g(log 5) = 0` (sealed `autocorr_endpoint_zero`), the inert prime 3 has weight 0, the
ramified 2 and 4 have weight `log 2`. So on pole-free level-5 windows

`weilFormK 5 g = (1/π) ∫₀^∞ ĝ² K₅`, `K₅(τ) = k(τ) + k_χ(τ) − √2 log 2 cos(τ log 2) − log 2 cos(τ log 4)`

(sealed `autocorr_eq_spectral_real`: `A_g(u) = (1/π)∫₀^∞ ĝ² cos(τu)`). That is level 4's kernel `KQ` with the one new term
`−log 2 cos(τ log 4)`. The certificate is `MagicKW` at level 5: frequencies `s_j > log 5`, coefficients `d_j`, photon
coefficient `c` with `Π = Π_{log 5}` (sealed `photon_reads_pole` with `L = log 5`), and

`F(τ) = (τ² + ¼)² (K₅(τ) + c Π(τ)) + Σ_j d_j cos(τ s_j) ≥ 0` for every `τ > 0`.

`Π_{log 5}(τ) = 2((1/2) sinh(L/2) cos(τL) + τ cosh(L/2) sin(τL))/(τ² + ¼) = (2/√5)(cos(τL) + 3τ sin(τL))/(τ² + ¼)`.

## Disclosure
Seen before: `2026-11-11_qi_four_magicW` (positive at level 4: normalised margins up to 1.415, a sparse 7-frequency
certificate with fine minimum 0.708); `2026-11-08_dedekind_gaussian_ladder` (the measured level-5 minimum `λK(5) = 1.182`,
against `λK(4) = 1.441`). Nothing of this run has been computed.

## QUESTION
Is there a level-5 `MagicKW` certificate with a positive normalised margin `m = min_τ F(τ)/(τ² + ¼)²`, with coefficients
small enough for a Lean check?

## Method (fixed before the run; level 4's method with the level-5 kernel, photon length and frequencies)
* `k`, `k_χ` by mpmath `digamma` (dps 30); `Π` by its closed form; kernel tables in parallel (`multiprocessing`, 14 workers)
  on the LP grid `τ ∈ {0, 0.005, …, 40}` and the fine grid `τ ∈ {0, 0.0005, …, 40}`; saved under `data/`.
* Configurations (each an LP, in parallel): `J ∈ {5, 10, 20, 40, 80, 160}` frequencies `s_j = log 5 + δ j`,
  `δ ∈ {0.025, 0.05, 0.1, 0.2}`, `|d_j| ≤ D`, `D ∈ {10, 100, 1000}`, `|c| ≤ 20`: 72 LPs (scipy `linprog`, HiGHS):
  maximise `m` subject to `K₅(τ) + c Π(τ) + Σ_j d_j cos(τ s_j)/(τ² + ¼)² ≥ m` on the LP grid.
* A sparse pass on the best configuration and on the smallest `J` reaching `m ≥ 0.05`: minimise `Σ|d_j|` subject to the same
  constraint with `m ≥ m*/2`.
* Every reported certificate is re-checked on the fine grid (normalised minimum and where), and on `τ ≥ 40` by
  `K₅ + cΠ − Σ|d_j|/(τ² + ¼)² ≥ K_low(40) − |c| Π_b(40) − Σ|d_j|/(40² + ¼)²`, with
  `K_low(τ) = 2(log(τ/2π) − 17/τ) + log 4 − √2 log 2 − log 2` (sealed `archKernel_ge_log_sharp`; `k_χ = k + π sech(πτ) + log 4`;
  increasing for `τ ≥ 3`) and `|Π(τ)| ≤ Π_b(τ) = 2(τ cosh(L/2) + ½ sinh(L/2))/(τ² + ¼)` (decreasing for `τ ≥ 1`).

## Controls (any failure makes the verdict inconclusive)
* `Π` closed form against mpmath `quad` of `∫_{−L}^{L} cosh(u/2) cos(τu) du`, `L = log 5`, at `τ ∈ {0, 0.7, 2.3, 5, 17}`: 1e−20.
* `k(0)` against `−γ − π/2 − 3 log 2 − log π`: 1e−25.
* `k_χ − k = π/cosh(πτ) + log 4` at `τ ∈ {0, 0.5, 1, 3, 10}`: 1e−25.
* The parallel kernel table equals a serial recomputation at 50 random grid points: 1e−14 (float64 storage).
* **The level-5 comb in spectral form** (new; checks the derivation of `K₅`): for the even window `g(u) = (a² − u²)⁴` on
  `[−a, a]`, `a = log 5/2`, the direct comb `2 Σ_{n ≤ 5} Λ(n)(1 + χ₋₄(n)) n^{−1/2} A_g(log n)` (Gauss–Legendre `A_g`) equals
  `(1/π)∫₀^{200} ĝ² (√2 log 2 cos(τ log 2) + log 2 cos(τ log 4))` (Gauss–Legendre `ĝ`, 400 panels): relative 1e−9.

## HYPOTHESIS
H: some configuration gives a certificate with fine-grid normalised minimum `≥ 0.05` on `[0, 40]`, the tail bound positive,
and `Σ|d_j| ≤ 1000`.

## WHAT WOULD REFUTE IT
R: the LP optimum `m` is `< 0` for every one of the 72 configurations.

## Verdict rule
* positive: H holds and every control passes.
* negative: R holds and every control passes.
* inconclusive: anything else.
A positive gives the data for a Lean proof of `lift` at level 5 (the level-4 checker with `log 5`, `√5` bounds and the
new cosine); it is not a proof of `PFLevelK 5`.

## NODES
None in the DAG; the target is a level-5 form of the intake `RH.QiLevelFour.MagicKW` (context only; no statement edited).
