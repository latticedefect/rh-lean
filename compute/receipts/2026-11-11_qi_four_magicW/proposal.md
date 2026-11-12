# qi_four_magicW — proposal (registered 2026-11-11, before any computation)

Tom: "Register and run", "Resume the search"; and "before you go off and calculate you need to multi-thread in sage and
likely run over night". The intake door `RH.QiLevelFour.pfLevelK_four_of_magicW`
(`intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean`, standard axioms) proves `PFLevelK 4` from a `MagicKW`
certificate: frequencies `s_j > log 4`, coefficients `d_j`, a photon coefficient `c`, with

`F(τ) = (τ² + ¼)² (K(τ) + c Π(τ)) + Σ_j d_j cos(τ s_j) ≥ 0` for every `τ > 0`,

`K`, `Π` as in `2026-11-11_qi_four_magic/proposal.md` (`K = k + k_χ − √2 log 2 cos(τ log 2)`, `Π = Π_{log 4}`). This run
searches for such a certificate. It proves nothing: a certificate counts only when the Lean `lift` field is proved.

## Disclosure
Seen before: `compute/receipts/2026-11-11_qi_four_magic` (inconclusive): the unweighted shape reached margin 0.21 on `τ ≤ 60`
with 80 frequencies, every coefficient at its bound (`Σ|d| = 200`), the tail not covered (`K` grows like `log τ`). In the
weighted shape the cosines enter divided by `(τ² + ¼)²` relative to `K + cΠ`, so the tail is controlled by `K + cΠ` alone.
Nothing of this run has been computed.

## QUESTION
Is there a `MagicKW` certificate with a positive normalised margin `m = min_τ F(τ)/(τ² + ¼)²`, with coefficients small enough
for a Lean check?

## Method (fixed before the run)
* `k`, `k_χ` by mpmath `digamma` (dps 30); `Π` by its closed form; kernel tables computed in parallel (`multiprocessing`, 14
  workers) on the LP grid `τ ∈ {0, 0.005, …, 40}` and the fine grid `τ ∈ {0, 0.0005, …, 40}`; saved under `data/`.
* Configurations (each an LP, run in parallel): `J ∈ {5, 10, 20, 40, 80, 160}` frequencies `s_j = log 4 + δ j`,
  `δ ∈ {0.025, 0.05, 0.1, 0.2}`, `|d_j| ≤ D`, `D ∈ {10, 100, 1000}`, `|c| ≤ 20`: 72 LPs. LP (scipy `linprog`, HiGHS):
  maximise `m` subject to `K(τ) + c Π(τ) + Σ_j d_j cos(τ s_j)/(τ² + ¼)² ≥ m` on the LP grid.
* A sparse pass on the best configuration and on the smallest `J` reaching `m ≥ 0.05`: minimise `Σ|d_j|` subject to the same
  constraint with `m ≥ m*/2`.
* Every reported certificate is re-checked on the fine grid (normalised minimum and where), and on `τ ≥ 40` by
  `K(τ) + cΠ(τ) − Σ|d_j|/(τ² + ¼)² ≥ K_low(40) − |c| Π_b(40) − Σ|d_j|/(40² + ¼)²`, with
  `K_low(τ) = 2(log(τ/2π) − 17/τ) + log 4 − √2 log 2` (sealed `archKernel_ge_log_sharp`; `k_χ = k + π sech(πτ) + log 4`;
  increasing for `τ ≥ 3`) and `|Π(τ)| ≤ Π_b(τ) = 2(τ cosh(L/2) + ½ sinh(L/2))/(τ² + ¼)` (decreasing for `τ ≥ 1`).

## Controls (any failure makes the verdict inconclusive)
* `Π` closed form against mpmath `quad` at `τ ∈ {0, 0.7, 2.3, 5, 17}`: 1e−20.
* `k(0)` against `−γ − π/2 − 3 log 2 − log π`: 1e−25.
* `k_χ − k = π/cosh(πτ) + log 4` at `τ ∈ {0, 0.5, 1, 3, 10}`: 1e−25.
* The parallel kernel table equals a serial recomputation at 50 random grid points: 1e−25.

## HYPOTHESIS
H: some configuration gives a certificate with fine-grid normalised minimum `≥ 0.05` on `[0, 40]`, the tail bound positive,
and `Σ|d_j| ≤ 1000`.

## WHAT WOULD REFUTE IT
R: the LP optimum `m` is `< 0` for every one of the 72 configurations.

## Verdict rule
* positive: H holds and every control passes.
* negative: R holds and every control passes.
* inconclusive: anything else.
A positive gives the data for a Lean proof of `lift` (grid, the sealed `archKernel_mono`, the `ArchEnclosure` tables,
`archKernel_ge_log_sharp`); it is not a proof of `PFLevelK 4`.

## NODES
None in the DAG; the target is the intake `RH.QiLevelFour.MagicKW` (context only; no statement edited).
