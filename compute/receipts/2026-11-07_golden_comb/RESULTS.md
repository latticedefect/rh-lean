# golden_comb — results

VERDICT: positive (by the registered rule: validation reproduces at equal J, every level converged, H1 and H2 hold).

| level x | golden minimum, J = 40 | golden minimum, J = 60 | change J 40→60 | ζ's minimum λ_ζ (widen_budget, J = 60) | ratio |
|---|---|---|---|---|---|
| 3 | 1.774446559 | 1.774445153 | 1.4e−6 | 9.453e−4 | 1.9e3 |
| 4 | 1.300776293 | 1.300774875 | 1.4e−6 | 9.878e−8 | 1.3e7 |
| 5 | 0.755545713 | 0.755514600 | 3.1e−5 | 3.146e−12 | 2.4e11 |
| 6 | 0.307629229 | 0.307579361 | 5.0e−5 | 8.216e−17 | 3.7e15 |
| 7 | 0.110645469 | 0.110610534 | 3.5e−5 | 1.077e−21 | 1.0e20 |
| 8 | 0.035997132 | 0.035981944 | 1.5e−5 | 1.408e−26 | 2.6e24 |
| 9 | 0.011937934 | 0.011931131 | 6.8e−6 | 1.382e−31 | 8.6e28 |
| 10 | 0.003220069 | 0.003216142 | 3.9e−6 | 2.178e−36 | 1.5e33 |
| 11 | 0.000875204 | 0.000874551 | 6.5e−7 | 1.432e−40 | 6.1e36 |

Golden minimum = `2λ + log 5`, `λ` the even photon-free minimum of `arch − ∑_{m<x} Λ(m)(1+χ₅(m)) m^{−1/2} A(log m)` (dps 100, N = 300).
Validation: the `n = 3`, `J = 60` row gives `λ = 0.08250362051979…`, `−0.1543315188120…`, `golden_arch_ground`'s `J = 60` values in every
printed digit. Each level 4–10 computed twice (as `n + 1` and as `n`): identical.

## Reading (written after the run)
- H1 holds: the golden form of `ζ · L(χ₅)` is positive on even photon-free windows at every level 3–11.
- H2 holds with room: the golden minimum is `10³`–`10³⁶` times ζ's at the same level.
- It is gapless too. The golden minimum falls by `1.7, 2.5, 2.8, 3.1, 3.0, 3.7, 3.7` per level from 4 to 11 (about `e^{−1.3}` per level
  at the end, the rate still rising); ζ's falls by `10⁴`–`10⁵` per level (about `e^{−11}`). The field `ℚ(√5)` slows the decay; it does
  not stop it. (The explicit formula reads the form as `∑ ĝ(γ)²` over the zeros of `ζ` and of `L(χ₅)`; with more zeros to fit, the
  ground state cannot be made as small.)
- `E_lit = nan` at `n = 5, 9`: the literal endpoint terms `m = 6, 10` are not prime powers (`log 0`); widen_budget's run records the same,
  and the matrix is removed before the form is assembled (`level`), so no minimum is affected.
- Numerical, finite-basis minima. `GoldenRH` is stronger than RH; positivity of the golden form at every level is RH for `ζ` and for
  `L(χ₅)` together.
