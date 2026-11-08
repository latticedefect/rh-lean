# golden_arch_ground — results

VERDICT: inconclusive (by the registered rule). Its validation clause compared a `J = 60` row with widen_budget's `J = 80` value
`λ(3) = 9.451·10⁻⁴`; the `J = 60` row gives `9.4533·10⁻⁴`. Against widen_budget's own `J = 60` row it agrees in all 20 printed digits
(`0.00094532792943942873`), so the script is reproduced; the clause as written is not met. Every other clause of "positive" holds.

| level x | λ_arch(x), J = 40 | λ_arch(x), J = 60 | golden photon-free min `2λ_arch + log 5` |
|---|---|---|---|
| 2 | 0.547035627113 | 0.547034929805 | 2.703 |
| 3 | 0.082504323236 | 0.082503620520 | 1.774 |
| 4 | −0.154330809812 | −0.154331518812 | 1.301 |

`λ_arch(x)` = minimum of `(1/π)∫₀^∞ ĝ² k / ‖g‖²` over even photon-free level-`x` windows (comb weight 0), dps 100, N = 300.
Threshold `−(log 5)/2 = −0.804719`. Validation (comb weight 1, n = 2, J = 60): `λ(2) = 0.547034929805`, `λ(3) = 0.000945327929`.

## Reading (written after the run)
- `λ_arch(4) = −0.15433`, converged (relative change `J = 40 → 60`: `4.6·10⁻⁶`, registered bound `10⁻³`), monotone in the level
  (`0.547 > 0.0825 > −0.154`), the two `λ_arch(3)` agree. It is above `−(log 5)/2` by `0.650`: on even photon-free windows the golden
  form `ζ · L(χ₅)` is positive at every level up to 4 with minimum `≈ 1.30 ‖g‖²` at level 4.
- These are variational minima over a finite basis (upper bounds for the true minimum); they fall with `J` by `≤ 10⁻⁶` here.
- Against `ζ` alone at the same levels: the archimedean form crosses `0` between levels 3 and 4, and the prime 2 (read from level 2)
  takes the level-3 minimum from `0.0825` to `0.000945`. In `ℚ(√5)` the prime 2 is inert and the conductor adds `log 5` to the kernel,
  so the golden form keeps a margin of order 1 through level 4.
- Not a proof. `GoldenRH` is stronger than RH (it also asks RH for `L(χ₅)`), and beyond level 4 the golden comb enters
  (`2 log 2` at `log 4`, `log 5` at `log 5`, `2 log 3` at `log 9`, `2 log 11` at `log 11`); nothing here covers those levels.
