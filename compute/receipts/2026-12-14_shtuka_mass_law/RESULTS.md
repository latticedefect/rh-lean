# shtuka_mass_law — results (2026-12-14)

VERDICT: positive

Every check of the Lean statements holds (no stop). The one finding beyond the Lean: the mass numerator is the full
product of the ζ(1 − k) numerators only up to rank 32; from rank 40 a factor cancels (37 first).

| check | result |
|---|---|
| (1) random reciprocal gluings, `n = 2..8`, positive / signed / disconnected weights | 3150 gluings, 0 failures of `∑m ∣ g`, `adj = c𝟏mᵀ` with `c ∈ ℤ`, `g = (−1)^{n−1}[X]χ_L`, `g` = signed `(χ_L/X)(0)` |
| of which `rank L < n − 1` (so `g = 0`) | 861 (all 750 disconnected gluings with `n ≥ 4`, and 111 others); `g = 0` with full rank only for signed weights with `∑m = 0` |
| (2) rank 16: `autE/gcd`, `autD/gcd`, sum | 405, 286, 691; `gcd = 2²⁹·3⁶·5³·7²` |
| rank-16 mass; `p = 2` | `691/277667181515243520000`; `18225·autD = 12870·autE`, `b + c = 31095 = 3²·5·691` |
| `691 ∣` gap and `691 ∣ 1 + p¹¹ − τ(p)`, primes `p < 60` | all 17 primes |
| `691 ∣ 1 + x²` for some `x` | never |
| (3) rank 24, `p = 2`: 23 gaps from Nebe–Venkov | all positive; product `g ≡ 0 (mod 131·283·593·617·691²·3617·43867)` |
| `lcm |Aut| = den`, `gcd(mᵢ) = 1`, `∑ mᵢ = num` | all true: at rank 24 the primitive weights sum to the mass numerator exactly |
| `c = g/∑mᵢ` | an integer, `3⁶⁶·5¹⁷·7¹¹·11·13·17·23·47·59·79·109·163·199·229·311·691·827·1069·1297·1319·1733·3803·11447·24989·26237·43627·44027·180491·181019·926567` |
| (4) numerator of `siegelMass n` against `|N_{n/2}|∏_{j<n/2}|N_{2j}|` | equal at `n = 8, 16, 24, 32`; ratio `1/37` at 40, 48, 56; `1/2183` at 64; `1/5411657` at 72–96 |

Read:

* The general law holds on every random gluing, including weights of mixed sign (positivity is not used) and
  disconnected gluings (rank below `n − 1`, `g = 0`), as the Lean proves.
* Rank 16: 691 is `(|Aut E| + |Aut D|)/gcd`, the sum of the primitive weights; reciprocity alone puts it in the gap.
* Rank 24: the primitive weights `lcm/|Autᵢ|` sum to exactly the mass numerator, so the law there is `num ∣ g` with
  nothing lost. Not predicted: `c` itself carries 691 once more, so `691³` divides the product of the 23 gaps (an
  observation at `p = 2`, not proved).
* Rank ≥ 40: the law (`num ∣ g`, `shtuka_siegel_law`) holds at every rung, but the numerator is no longer the whole
  product of the breaks: 37 (from `N₃₂`) cancels against `B₃₆`'s denominator at rank 40, and more primes cancel
  higher up (`2183 = 37·59` at 64, `5411657 = 37²·59·67` from 72; these are irregular primes `p` meeting the
  denominator of `B_{p−1}`). The Lean states the breaks explicitly only at 16, 24 and 32, where the identity holds.
