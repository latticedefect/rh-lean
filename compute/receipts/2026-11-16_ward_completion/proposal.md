# ward_completion — proposal (registered 2026-11-16, before any computation)

Tom: "Yes, check Ward" (to: does the Ward counterterm itself supply the completion that
`RH.Sections.riemannHypothesis_of_grass_completions` / the sealed `RH.Hammer.WeilCohnElkies.WeilMagicP` asks for at every level).

## Earlier runs of the idea (read 2026-11-16)
* `grassmann_ward` (2026-10-22, side session): mean square of the Ward product against `1/ζ` in a Gaussian weight; converges.
* `2026-10-26_ward_identity`: NEG ("three photon-line subtractions are one identity").
* `2026-10-30_deep_bridge`: raw partial Euler products near the line, NEG.
* `2026-11-14_ward_sections`: POS, reach SHORT (distance of `ζ·R_P` from 1 in the sections door's norm falls like `P^{1−2σ}/log²P`).
None evaluated the Ward term as a kernel added to the level kernel `Ex`, or its sign.

## Objects (fixed before the run)
* `L = log x`. `k(τ) = Re ψ(¼ + iτ/2) − log π` (`RH.Thesis.archKernel`).
* `Ex(x, τ) = k(τ) + Σ_{p ≤ x} log p · (1 − P_{p^{−1/2}}(τ log p))`, `P_r(θ) = (1 − r²)/(1 − 2r cos θ + r²)` (the sealed `Ex`).
* The Ward factor `exp(li(x^{1−s})) = exp(−E₁((s−1)L))`; `R_x = ∏_{p≤x}(1 − p^{−s})·exp(−E₁((s−1)L))`. Its contribution to the
  kernel `k − 2 Re(R_x′/R_x)` at `s = ½ + iτ` is `W(x, τ) = 2 Re(x^{1−s}/(1−s)) = 2√x (½ cos τL + τ sin τL)/(¼ + τ²)` (by hand).
* `photonK(L, τ) = ∫_{−L}^{L} cosh(t/2) cos(τt) dt` (the sealed `photonK`), in closed form.
* Levels `x ∈ {3, 4, 5, 6, 8, 10}`; grid `τ ∈ {0.0025 k : k = 1 … 160000}` (`0 < τ ≤ 400`).
* `m₀(x) = min_τ (Ex + W)`; `m₁(x) = max_c min_τ (Ex + W + c·photonK)` (one-parameter maximin, by bisection on the
  value with a feasibility interval for `c`); the same two without `W` (`m₀ʳᵃʷ`, `m₁ʳᵃʷ`) for comparison. For each, the `τ` where
  the minimum is attained.

## Hypotheses and decision rules
* **H1 (Ward alone):** POS if `m₀(x) ≥ 0` at every level; NEG if `m₀(x) < 0` at any level. Registered expectation: NEG (by hand
  at `x = 3`: about `−4.8` at `τ → 0`, about `−2.5` near `τ = 2π/log 2`).
* **H2 (Ward plus the photon):** POS if `m₁(x) ≥ 0` at every level; NEG if `m₁(x) < 0` at any level. Registered expectation: NEG.
* VERDICT: POS if H2 is POS and the controls pass; NEG if H2 is NEG and the controls pass; INCONCLUSIVE if a control fails.
  (A POS would mean the Ward counterterm is a completion at the six levels tested on this grid, not a proof at any level.)

## Controls
* **C1 (the Ward term):** at `x = 3, 7` and `τ ∈ {0.3, 2, 9.06, 25}`, `W(x, τ)` equals `−2 Re` of the numerical `s`-derivative of
  `−E₁((s−1)L)` (mpmath, central difference `h = 10⁻⁶`) to `10⁻⁶` relative.
* **C2 (the Ward term is far):** for the window `g(w) = cos²(πw/L)` on `|w| ≤ L/2` (0 outside) at `x = 3, 7`,
  `(1/π)∫₀^∞ ĝ(τ)² W(x, τ) dτ = 0` to `10⁻⁶ · (1/π)∫₀^∞ ĝ² |W|` (quadrature to `τ = 2000`), so adding `W` does not change the
  Weil form on windows.
* **C3 (Ex):** `Ex(x, τ)` equals `k(τ) − 2 Σ_{p≤x} Σ_{k≥1} log p · p^{−k/2} cos(kτ log p)` (60 terms) to `10⁻⁹` at 20 points.
* **C4 (photonK):** the closed form equals numerical quadrature to `10⁻⁹` at 20 points.
