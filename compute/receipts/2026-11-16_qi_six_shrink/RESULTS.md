# qi_six_shrink — results

**VERDICT: INCONCLUSIVE by the rule** (control C_scale fails; H would be true otherwise).

* **C_scale FAILS:** the piece-count estimate gives `N₂ = 91.7` (`N₃ = 25.6`) for level 5's certificate, whose checker used 664 pieces:
  the estimate is optimistic by a factor `7.2` (second order) and `26` (third order). Its form (curvature against margin) is the
  right one, but level 5's checker loses more per piece (the sech bound, the interval evaluation) than the estimate assumes.
  `Pi_closed6 7.9e−31`, `comb_spectral 5.6e−14` pass.
* 54 of 108 LPs give a valid certificate (fine-grid minimum `> 0`, tail `> 0`); the others are infeasible at the target margin
  (HiGHS status 15 or infeasible), mostly at `E = 1.5` and `δ = 0.05`.
* Smallest estimated cost: `J = 160`, `δ = 0.025`, `E = 4`, `T = 400`, `m_t = 0.01`, `κ = (T/π)²`: `Σ|d| = 14,785`,
  `Σ|e| = 4`, `N₂ = 1605`, `N₃ = 452`. Calibrated by C_scale: about `11,600` pieces either way, `17×` level 5. Smallest `Σ|d|`
  among the cheapest: `J = 320`, `δ = 0.025`, `m_t = 0.01`: `Σ|d| = 4,432`, `N₂ = 2273`.
* The cost is dominated by the unweighted far cosines over `[0, T]` (`T = 400`, `Σ|e|` at its cap `4` in every cheapest
  certificate): the small-`τ` weighted part is no longer the binding one.

Reading: a level-6 certificate exists and its kernel check is about 12,000 pieces at level 5's checker, about 3,000 chunks of four,
roughly a day of `decide +kernel` at level 5's rate (92–143 s per chunk) on 5–12 processes. Shrinking further needs the far
cosines over a shorter range (a sharper tail bound, so `T` can come down) or a sharper checker.
