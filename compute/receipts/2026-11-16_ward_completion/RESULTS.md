# ward_completion — results

**VERDICT: INCONCLUSIVE by the rule** (C2 and C3 fail; C2 was a wrong control, C3 a tolerance below its own truncation). H1 NEG, H2 NEG. What it shows:

1. **Corrected after the run (Tom: "you made a mistake or a bad assumption"): the Ward term is an admissible completion,
   and it is the photon.** C2 was a wrong control: its window `cos²(πw/L)` has a pole moment, while `PFLevel` asks only for
   photon-free windows. Exactly, `W(x, τ) = 2√x(½cos τL + τ sin τL)/(¼ + τ²) = 2∫_{−L}^{∞} e^{−v/2} cos(τv) dv
   = 2·photonK(L, τ) + 2∫_{L}^{∞} e^{−v/2} cos(τv) dv` (`data/posthoc.json`: error `≤ 4·10⁻¹⁵` at `x = 3, 7, 10`): the photon
   kernel at weight 2 plus a tail supported beyond `log x`. Its pairing with a window is the product of the window's two pole
   moments (C2's `0.609` is that, `2 × 0.3047`), and on a photon-free window it is `10⁻¹⁷` of its absolute pairing
   (`wc_posthoc.py`, `g = cos² − β cos⁶`, pole moment `0`). So the Ward counterterm is admissible on the windows `PFLevel` uses,
   and it adds nothing the free photon weight `c` does not already have, except a far tail. (C1 PASS `≤ 7·10⁻¹³`.)
2. **Even admitted, it does not make the kernel nonnegative (H1, H2).**

| `x` | `min Ex` | `min (Ex + W)` | best `c`, `min (Ex + W + c·photonK)` at `τ` | without `W`: best `c`, min | grid fraction negative |
|---|---|---|---|---|---|
| 3 | −11.72 | −4.79 (τ→0) | 6.03, −3.389 at 108.7 | 7.56, −3.389 | 6.2% |
| 4 | −11.72 | −3.72 (τ→0) | 0.11, −3.402 at τ→0 | 2.77, −3.403 | 5.8% |
| 5 | −14.32 | −5.38 (τ→0) | 0.37, −4.041 at τ→0 | 2.86, −4.091 | 8.8% |
| 6 | −14.32 | −4.53 (τ→0) | 0.12, −4.040 at τ→0 | 2.50, −4.109 | 8.8% |
| 8 | −16.69 | −5.38 (τ→0) | 0.08, −4.956 at τ→0 | 2.37, −4.966 | 11.5% |
| 10 | −16.69 | −4.84 (74.26) | 1.92, −4.748 at 74.26 | 3.78, −4.746 | 11.3% |

   With the photon at its best weight, `W` moves the minimum by at most `0.07`: the photon kernel already does what `W` does
   near `τ = 0`, and at large `τ` (`108.7` at `x = 3`, `74.3` at `x = 10`) `W` is `O(√x/τ)` while the deficit is the primes'
   whole local factors (`log 2 · (1 − P_{2^{−½}})` reaches `−3.35`).
3. Controls: C1 PASS (`≤ 7·10⁻¹³`), C4 PASS (`9·10⁻¹⁶`), C3 fails on its own truncation (`1.54·10⁻⁹` against `10⁻⁹`; the
   60-term tail at `p = 2` is `1.3·10⁻⁹`).

So the Ward factor is the photon on the windows that matter, plus a tail beyond `log x`, and with it the kernel stays
negative at every level tested: the completion `riemannHypothesis_of_grass_completions` needs must come from far frequencies
that the Ward factor does not supply (a finite cosine sum, as the certificates use, or a tail that is not this one). The Ward
factor's role stays the mean-square convergence of `2026-11-14_ward_sections`, a different statement.
