# step_domination_v2 — results (run and written up 2026-11-14)

VERDICT: NEG (every control passes; as a form the sealed step fails at `ε = 1/2` for `n = 2, 3, 4`: least eigenvalues of `W_{n+1} − ½W̃_n` are −0.3663, −0.6654, −0.8333, the same to four digits at basis sizes 24, 36, 48; the weight the level below can carry is `κ_2 ≈ 1.2·10⁻⁶`, and below `2·10⁻⁷` at `n = 3, 4`). With H1 of the first run (the inequality also fails pointwise at every `n` and `ε`). No POS case.

Every number is in `data/results.json`.

## Controls
* **C7 PASS (the first run's tolerance):** photon-free least eigenvalues at sizes 24, 36, 48: level 2 `0.54751, 0.54729,
  0.54720` (earlier run `0.5470`); level 3 `9.802, 9.590, 9.527 (·10⁻⁴)` (earlier `9.451·10⁻⁴`); the full form at level 3
  `6.3, 5.8, 5.7 (·10⁻⁸)`, nonnegative. With the box in the basis the values are within `2.5·10⁻⁴` and `1.5%` of the earlier
  run at size 36 and still decreasing toward it.
* **C5′ PASS:** Gram matrix by Plancherel against direct integrals: `7·10⁻¹⁰`.
* **C8 PASS:** the box's archimedean integral at `h = log 3/2`: `−1.943356403973` against mpmath's `−1.943356403971`.

## The step as a form
Least eigenvalues relative to the `L²` Gram matrix at sizes 24, 36, 48:

| n | level `n+1`, all windows | level `n+1`, photon-free | stretched level `n` | step at ε = 1/2 | step at ε = 1/10 | `κ_n` |
|---|---|---|---|---|---|---|
| 2 | 6.3, 5.8, 5.7 (·10⁻⁸) | 9.80, 9.59, 9.53 (·10⁻⁴) | 1.339, 1.333, 1.332 (·10⁻³) | −0.36629, −0.36631, −0.36632 | −0.8001, −0.8005, −0.8006 | 1.26, 1.18, 1.15 (·10⁻⁶) |
| 3 | 1.01, 0.91, 0.85 (·10⁻¹²) | 1.31, 1.12, 1.05 (·10⁻⁷) | 6.3, 5.8, 5.7 (·10⁻⁸) | −0.66536, −0.66541, −0.66543 | −1.265, −1.268, −1.269 | at the tolerance (printed 1.6·10⁻⁷) |
| 4 | 1.2, 0.9, 0.5 (·10⁻¹⁶) | 4.4, 4.3, 3.9 (·10⁻¹²) | 1.01, 0.91, 0.85 (·10⁻¹²) | −0.83317, −0.83330, −0.83334 | −1.644, −1.658, −1.661 | at the tolerance (printed 1.4·10⁻⁸) |

* **H3′ holds.** At `ε = 1/2` there is a level-`(n+1)` window with `W_{n+1}(g) − ½W̃_n(g) ≈ −0.37‖g‖²` (`n = 2`), `−0.67‖g‖²`
  (`n = 3`), `−0.83‖g‖²` (`n = 4`). These are values on explicit windows of the basis; by the easy half of the duality (if
  the step's inequality held with any far terms, the form would be nonnegative on every window) the step's hypothesis is
  false at `ε = 1/2` for these `n`, whatever the far frequencies. The Lean statement of that half is
  `RH.Sections.stepForm_nonneg_of_domination` (intake).
* **`κ_n`.** The step can hold only with `1 − ε ≤ κ_n`: at `n = 2`, `κ ≈ 1.2·10⁻⁶`, the ratio of the level-3 form's least
  value (`5.8·10⁻⁸`) to the stretched level-2 form on that window (about `0.05`). At `n = 3, 4` the level form's least
  value (`10⁻¹²`, `10⁻¹⁶`) is below the registered tolerance and the printed `κ` is the tolerance over the slope; the same
  ratio gives about `10⁻¹⁰` and below.
* So the level below can enter the step with a weight of about a millionth at level 3 and far less above: the sealed step
  restates the level it is meant to reach. It is not an induction.

## What the run does not say
* It does not say a level fails: the level forms are nonnegative at every size (level 3 is sealed; levels 4 and 5 are
  positive to the resolution, level 5 at the edge of double precision).
* The numbers are floating point on a finite basis; a negative eigenvalue is a computed value on an explicit window, not a
  kernel-checked bound.
* By-product (not registered): the full form's least value is far below the photon-free one at each level and close to the
  photon-free value one level up (`5.8·10⁻⁸` at level 3 against `1.1·10⁻⁷` photon-free at level 4; `9·10⁻¹³` at level 4
  against `4·10⁻¹²` at level 5).

## After the run (not registered; `sd2_posthoc.py`, `sd2_posthoc_dim.py`, the run's matrices)
* **The photon (Tom: "are you thinking and acconting for the photno").** The sealed step carries the photon term on both
  sides and the table above is over all windows. Restricted to the photon-free level-`(n+1)` windows (zero pole moment,
  `posthoc_photon.json`, sizes 36 and 48): the step form at `ε = 1/2` has least eigenvalue `−0.3343, −0.6422, −0.8282`
  (`n = 2, 3, 4`) and `−0.799, −1.254, −1.657` at `ε = 1/10`; the largest weight is `κ = 1.57·10⁻³` at `n = 2`
  (the photon-free level-3 minimum `9.6·10⁻⁴` over the lower form's value there), `6·10⁻⁷` at `n = 3`, at the tolerance at
  `n = 4`. The stretch does not keep a window photon-free, but the pole moment it creates is small
  (`M₀(g stretched)²/‖g‖² < 10⁻⁴`), and removing the lower form's pole term changes nothing in the digits shown.
* **The dimension (Tom: "at what dimension?").** On the nested subspaces spanned by the first `d` basis windows (the box,
  then the tapered cosines; `posthoc_dim.json`), the step form at `ε = 1/2` is positive at `d = 1` (`+0.031, +0.009, +0.049`
  for `n = 2, 3, 4`), about zero or slightly negative at `d = 2` (`−0.008, −0.003, 0.000`), and negative from `d = 3` or `4`
  (`−0.326, −0.162, −0.001` at `d = 3`; `−0.365, −0.416, −0.339` at `d = 4`), reaching its limit by `d ≈ 4, 7, 10`. On
  photon-free windows the same one dimension later. The failure is in the lowest two or three modes.
* **Why the stretch fails (Tom: "are we not accounting for a chenage in dim").** The stretch is one-to-one between the level-
  `(n+1)` windows and the level-`n` windows: it adds no direction. The level-`(n+1)` form's near-zero direction is carried by
  it to an ordinary level-`n` window, where the lower form is of order `0.05‖g‖²`. The open statement `widen_core` is the other
  comparison (the same form on the wider window space) and is not what this run measures.
* **Lean.** `RH.Sections.stepForm_nonneg_of_domination` and `not_domination_of_stepForm_neg`
  (`intake/raw/plans_2026-11-14/sections/SectionsStep.lean`, no `sorry`, standard axioms): the step's inequality with any far
  frequencies implies `(1 − ε)·(stretched lower form) ≤ W_{n+1}` on every window, so a window where that fails refutes the
  step at that `ε`. The windows themselves are computed in floating point, not kernel-checked.
* **What the photon does at the widening step (Tom: "so what does the photon do at the widening step"; read from
  `2026-11-01_widen_budget`, K4 and its table, with this run's numbers).** Without the pole term the level's form has exactly
  one negative direction (every level of that run's grid). The pole term is rank one and positive and cancels it, only just:
  the resolvent `R = cᵀA₀⁻¹c` is `−½` to seven digits and the margin `−(1 + 2R)` is `4.24·10⁻⁸`, `5.48·10⁻¹³`, `6.5·10⁻¹⁸` at
  levels 3, 4, 5 (level 3 converged). This run's least value of the full form (`5.8·10⁻⁸`, `9·10⁻¹³`) is that margin seen as
  an eigenvalue: the full form's near-zero direction is the photon's. On photon-free windows the pole term is off and the
  least value is the second eigenvalue of the pole-free form (`widen_budget`: equal to four digits), so the widening step
  says that the wider window gives the pole-free form no second negative direction. Not found stated in the record: the
  photon's margin at one level is within a factor 2 to 13 of the photon-free minimum one level up (`4.24·10⁻⁸` against
  `9.86·10⁻⁸`; `5.48·10⁻¹³` against `3.13·10⁻¹²`; `6.5·10⁻¹⁸` against `8.2·10⁻¹⁷`, the last two unconverged), and in this run
  `5.8·10⁻⁸` against `1.1·10⁻⁷`, `9·10⁻¹³` against `4·10⁻¹²`.
