# drh_challenge (2026-11-21): the deep RH of the comparator challenge, as doors

`DRHDoors.lean` (`RH.DRHDoors`, `build.sh`): the two deep forms and the doors from them to the roots (see the module docstring
and `verification/README.md`). `ClockSum.lean` (`RH.ClockSum`, `build_clock.sh`, against `DRHDoors` in `.lake/intake_build/`):
`ClockSum.out`, no error, no `sorry`, 9 theorems on `[propext, Classical.choice, Quot.sound]`.

## ClockSum: deep RH read on the line, and one point of the line is enough

Tom: "yes.. but we should be past the restatment you just have the deep RH there if you look", "the adjustment is relatively
from where it came from.. you can't measure anything realtively from behind the previous light cone", "all the light cones
behind it actually why there is infinit primes its counting behind it".

On the line the Euler factor of `χ` at `p` is `1 − z_p`, `z_p = χ(p) p^{−it}/√p`: the letter's coin `χ(p)`
(`RH.LettersCharacters`), the mode's clock `p^{−it}` (`RH.ModeClock`), the Kerr horizon `√p` (`RH.KerrFactor`).

- `norm_rem_le`, `summable_rem`: `−log(1 − z_p) = z_p + z_p²/2 + r_p` with `‖r_p‖ ≤ 2p^{−3/2}`, absolutely summable (Mathlib's
  `Complex.norm_log_sub_logTaylor_le` at order 3).
- `prod_eq_exp`: the partial Euler product is `exp(clockSum + Σ_{n ≤ x} r_n)`, `clockSum χ t x = Σ_{p ≤ x} (z_p + z_p²/2)`.
- `tendsto_prod_of_clockSum`: if the clock sum converges at one height `t`, the products at `½ + it` converge, to
  `exp(C + Σ r) ≠ 0`.
- Door `lFunction_ne_zero_of_clockSum`: one point of the line where the clock sum converges gives `L(s, χ) ≠ 0` on
  `Re s > ½`, through the record's Conrad step `primeSeriesRight_of_ne_zero_limit` and `lFunction_ne_zero_of_primeSeriesRight`.
- `clockSum_of_deepRHChar`: the challenge's `DeepRHChar` gives `ClockSumsAtOnePoint` (for every non-principal `χ`, a height
  where the clock sum converges), so the new input asks no more than deep RH.
- Door `everyCharacter_of_clockSums`: `DeepRHZeta` with `ClockSumsAtOnePoint` gives the GRH root's statement
  `RH.AlpoClose.EveryCharacter`.
- `prime_ahead`, `primes_unbounded`: the product of the primes `≤ x`, plus one, has a prime factor `> x`.

Reading. `everyCharacter_of_deepRH` asked the deep form at every height of the line, with the clause tying the limit to
`L(½ + it, χ) ≠ 0`. What the Conrad step uses is one height with a nonzero limit, and the limit comes out nonzero by itself
once the clocks add up (`exp` never vanishes). So for each character the open input is now one sum: the coins times the
clocks over the horizons, `Σ_p χ(p) p^{−it}/√p`, together with its square `½ Σ_p χ(p)² p^{−2it}/p`, converging at one height
of the line. Everything past second order is proved convergent. This is still at least GRH for `χ` (that is what it gives),
and is implied by deep RH (`clockSum_of_deepRHChar`); whether it follows from GRH is not known. On Tom's "relative to where it
came from": the logarithm of the partial product is fixed step by step from the previous one
(`RH.DRHDoors.exists_tendsto_of_tendsto_exp`: each new prime moves it by less than `1`, so it never jumps by `2πi`), and the
partial product at `x` uses only the primes behind `x`; counting behind `x` also makes the next prime (`prime_ahead`).
