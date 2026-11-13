# qi_six_magicW — run

- QUESTION: is there a level-6 weighted dual certificate for the ℚ(i) form (kernel K₆ = K₅ − (4 log 5/√5) cos(τ log 5), photon Π_{log 6}, frequencies > log 6; shape A as level 5, shape B with unweighted far cosines) with a positive normalised margin and coefficients small enough for a Lean check?
- NODES: none (context: the intake ℚ(i) route `RH.QiCheck5.riemannHypothesis_of_pfLevelK_ge_six`; target a level-6 form of `RH.QiLevelFive.MagicKW5`)

## Proposal
Registered in `proposal.md` (commit 0a6514ca) before any computation.

## Run
- command: `sage -python compute/sage/qi_six_magicW/qi_six_magicW.py` (Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; macOS-26.5.1-arm64-arm-64bit-Mach-O; 4 worker processes)
- repo commit at the run: 114d178f326672ee67a246d8a53189ef23de5813
- wall time: 248.3 s
- data: `data/tables.npz` (LP-grid kernel tables), `data/rows.json` (every LP, its certificate, rechecks)

## Notes (written after the run)

**Verdict.** `inconclusive` by the registered rule: H fails (no LP of either shape reached `m > 0`, so no sparse pass ran),
and R fails only because one of the 144 LPs (shape B, `J = 80`, `δ = 0.2`, `D = 1000`) ended with HiGHS status 15 (model
status unknown, primal feasible). All 143 solved LPs have `m < 0`. Best: shape A `m = −0.1439` (`J = 160`, `δ = 0.05`,
`D = 1000`, `Σ|d| = 141,716`, `c = +0.688`); shape B `m = −0.0816` (`J = 160`, `δ = 0.05`, `D = 1000`, `Σ|d| = 144,864`,
`Σ|e| = 0.25`, `c = +1.046`). Controls pass.

**Where it binds.** In all 143 solved LPs the minimum of `K₆ + cΠ + Σ e_j cos(τ s_j)` on `[10, 60]` lies at
`τ ∈ [27.2, 27.4]`. On the run's LP grid `K₆` is negative on `[0, 1.42]`, `[3.10, 4.64]`, `[7.285, 8.675]` and
`[27.08, 27.51]`, minimum `−0.2155` at `τ = 27.294` (the registered estimate, `−0.17` at `τ = 6π/log 2 ≈ 27.19`, had the place
and the sign, not the depth). The first three stretches are absorbed by the weighted cosines, whose weight
`(τ² + ¼)²` is at most `6·10³` there; at `τ = 27.3` it is `5.6·10⁵`, so `Σ|d| ≈ 1.4·10⁵` lifts the dip only to about `−0.14`
(shape A).

**Margins by `J`** (best over `δ`, `D`; all at `D = 1000`):

| J | 5 | 10 | 20 | 40 | 80 | 160 |
|---|---|---|---|---|---|---|
| A | −0.722 | −0.447 | −0.329 | −0.296 | −0.221 | −0.144 |
| B | −0.626 | −0.372 | −0.228 | −0.151 | −0.122 | −0.082 |

**Post hoc (on this run's data, no verdict).** The photon coefficient is positive in every best LP (`+0.65` to `+2.8`),
unlike levels 4 and 5: `Π_{log 6}(27.295) = −0.102`, so the photon works against the dip, and `c > 0` serves small `τ`
(`Π_{log 6}(0) = 10/√6 = 4.08`). In every shape-B LP `Σ|e_j|` sits at its cap `0.25`: the unweighted far cosines are the
lever at the dip. The measured `λK(6) = 0.36647` (`2026-11-08_dedekind_gaussian_ladder`) is positive, so these margins
measure the reach of the two certificate families, not the sign of the form.

**Consequence.** No level-6 certificate; the Lean chain for `PFLevelK 6` was not started.

**Leads, not registered, nothing computed:** shape B with a larger `e` budget (the tail at 60 affords
`Σ|e_j| < K_low(60) − |c| Π_b(60) ≈ 0.78 − 0.048|c|`); several photons `Π_L`, `L ≥ log 6` (each reads `π M₀² = 0` on level-6
windows by the sealed `photon_reads_pole`), whose phase at `τ ≈ 27.3` can be chosen.
