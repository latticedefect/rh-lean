# kerr_complex_time — notes (2026-11-07)

Tom: "−k should be put in complex time, u and v the two fixed points", "formalize and try it", "we have the sheet swap for that it
involutes". Source of the Kerr formulas: `intake/raw/openai_near_kerr/paper.pdf` §7.1 (OpenAI, near-Kerr C² inextendibility).
`KerrComplexTime.lean`: 19 theorems, no `sorry`, standard axioms; intake, not built.

* **Two fixed points.** `Δ = r² − 2Mr + a² = (r − r₋)(r − r₊)` (`delta_eq`); `r₊ + r₋ = 2M`, `r₊ r₋ = a²`, `r±² + a² = 2M r±`.
* **Surface gravities.** `κ₊ r₊ = κ₋ r₋` (`kappa_mul`), `κ₋/κ₊ = r₊/r₋` (`kappa_ratio`): the inner horizon's blueshift beats the outer
  redshift by the horizon ratio.
* **Tortoise split.** `(r² + a²)/Δ = 1 + (1/(2κ₊))/(r − r₊) − (1/(2κ₋))/(r − r₋)` (`tortoise_split`), so
  `r* = r + (1/(2κ₊)) log|r − r₊| − (1/(2κ₋)) log|r − r₋|` (`tortoise_hasDerivAt`): each fixed point carries a log with weight `±1/(2κ±)`.
* **Complex time.** The boost `(u, v) ↦ (e^{−κt}u, e^{κt}v)` keeps `uv` and fixes the horizons `u = 0`, `v = 0` (`boost_mul`); at `t = iτ`
  it is the rotation `z ↦ e^{iκτ}z`, period `2π/κ` (`rotation_periodic`); the Wick-rotated lapse `e^{−iκ(u+v)}` has modulus one
  (`wick_lapse_norm`): the paper's blueshift becomes a phase. With `κ` imaginary the logs of the tortoise split become `|r − r±|^{iτ}`,
  Mellin characters at the two fixed points (by hand, not in Lean).
* **Golden Kerr.** Spin `a = 2M/√5` gives `r± = M(1 ± 1/√5)`, `a < M`, `κ₋/κ₊ = φ²` (`golden_kerr`); over `ℚ(√5)` the sealed sheet swap
  `σ : √5 ↦ −√5` exchanges the two horizons (`sheet_swap_horizons`), hence (by `kappa_mul`) the two surface gravities and the two
  thermal circles `2π/κ±` (`β₊/β₋ = φ²`, `β₊ − β₋ = 8πM`, `β₊β₋ = 64π²M²`: by hand from `κ± = 1/(2M(√5 ± 1))`).
* Reading (Tom's, with the paper): evolution through the inner horizon is generically not even C² (the blueshift `e^{κ₋T}`); the other
  sheet is reached by the involution `σ`, not by evolution. For golden Kerr that involution is literally the exchange of the two
  horizons. Not tested against any RH statement yet.
