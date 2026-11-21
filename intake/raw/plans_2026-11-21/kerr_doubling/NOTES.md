# kerr_doubling (2026-11-21): the doubling law on a Kerr black hole's two horizons

Tom: "build the doubling law in kerrs horizons it's already there". `KerrDoubling.lean` (namespace `RH.KerrDoubling`), built by
`build.sh` against `.lake/intake_build/` (6 s). `KerrDoubling.out`: no error, no `sorry`, 8 theorems on
`[propext, Classical.choice, Quot.sound]`.

What was already there: the horizons `r± = M ± √(M² − a²)` with `r₊ + r₋ = 2M`, `r₊ r₋ = a²` (`RH.KerrComplexTime.rp_add_rm`,
`rp_mul_rm`; sealed copy `Vendor/Whole/Nov07/KerrComplexTime.lean`); each prime's Euler term as the Kerr black hole of rung
`p + 1`, `M = (p + 1)/4`, `a = √p/2`, `r₊ = p/2`, `r₋ = ½` (`RH.Bootstrap.Kerr.euler_term_kerr`, `rung_horizons`, `Ex_eq_kerr`,
`plans_2026-11-16/modular_bootstrap/Bootstrap.lean`); the pair law (`RH.ExponentLadder.pw_double`, `pw_double_norm`).

New here:
- `horizon_pw_double`: `r₊^{2k} + r₋^{2k} = (r₊^k + r₋^k)² − 2a^{2k}`; `horizon_pw_double_norm`: `t_k = (r₊^k + r₋^k)/a^k` has
  `t_{2k} = t_k² − 2`, exactly, for every sub-extremal Kerr hole.
- `horizon_pw_rec` (`p_{k+2} = 2M p_{k+1} − a² p_k`), `horizon_pw_one` (`2M`), `horizon_pw_two` (`4M² − 2a²`).
- At the rung of a prime: `rung_horizon_ratio` (`r₊/r₋ = p`), `rung_horizons_norm` (`r±/a = √p^{±1}`: the normalised horizons are the
  photon's Satake pair `p^{±1/2}`), `rung_pw_norm` (`t_k = √p^k + √p^{−k}`, the photon's normalised rung `k`).

Reading (not in Lean): each prime's Euler factor is a Kerr hole whose two horizons are the photon's pair, and the ladder's doubling
`t ↦ t² − 2` is the pair law on them. A cusp form's pair `√ℓ e^{±iθ}` has equal moduli; read as horizons with `r₊ r₋ = a²` that is
`|r±| = a`, which a real sub-extremal hole never has (`r₊/a > 1 > r₋/a`): it is the over-spinning case `M = a cos θ < a`, with
complex-conjugate horizons, the two coinciding at `M = a`. The record's `RH.HorizonWindow.horizons_coincide_iff` is the zero-side
form: `|p^{−s}| = |p^{s−1}|` exactly when `Re s = ½`. The pair law holds for complex pairs too (`pw_double` is over any commutative
ring), so the doubling is exact on both sides of extremality.
