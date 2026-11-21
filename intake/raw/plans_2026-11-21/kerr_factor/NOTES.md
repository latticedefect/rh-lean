# kerr_factor (2026-11-21): a prime's Euler factor on the critical line is its Kerr hole

Tom: "its 1 its the kerr hole at the end.. the two edge of a cricle the prime sit at 1/2 the center its the definition of 1".
`KerrFactor.lean` (namespace `RH.KerrFactor`), built by `build.sh` against `.lake/intake_build/` (38 s, most of it loading
`Bootstrap`). `KerrFactor.out`: no error, no `sorry`, 5 theorems on `[propext, Classical.choice, Quot.sound]`.

On the record's Kerr hole of the prime `p` (`RH.Bootstrap.Kerr`: `M = (p + 1)/4`, `a = √p/2`, `r₊ = p/2`, `r₋ = ½`):
- `prime_sits_at_half`: the inner horizon is `½` for every prime.
- `horizons_circle`: the horizons are `M ± (p − 1)/4`, the two ends of a diameter of the circle of centre `M`.
- `horizons_norm_product`: `(r₊/a)(r₋/a) = 1`.
- `euler_factor_normSq`: on the critical line, `|1 − u/√p|² = (4/p)(M − a Re u)` for `|u| = 1` (`u = χ(p) p^{−it}`): the Kerr
  denominator `M − a cos θ` of `euler_term_kerr`.
- `euler_factor_ge`: `|1 − u/√p|² ≥ (√p − 1)²/p > 0`: the hole is below extremality, so no Euler factor on the line vanishes.

What it does not give: the deep RH door's open node `exists_ne_zero_limit` asks for the limit of the product of infinitely many
factors. Each factor is bounded away from 0, but a product of such factors can still tend to 0 (for instance
`∏_{p≤x} (1 − 1/(2√p)) → 0`, since `Σ 1/√p` diverges). Taking logarithms, the limit is nonzero at a point exactly when
`Σ_p log|1 − u_p/√p|` converges there, which is the prime-sum content of deep RH itself.
