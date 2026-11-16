# ward_completion — results

**VERDICT: INCONCLUSIVE by the rule** (C2 and C3 fail). H1 NEG, H2 NEG. What it shows:

1. **The Ward term is not a far completion (C2).** On the critical line the Ward counterterm adds
   `W(x, τ) = 2√x (½ cos τL + τ sin τL)/(¼ + τ²)` to the level kernel (C1: equal to the numerical derivative of `−E₁((s−1)L)`
   to `10⁻¹²`). Paired with a window's `ĝ²` it does not vanish: `(1/π)∫ĝ²W = 0.609` at `x = 3` and `1.951` at `x = 7`, 80% and
   71% of `(1/π)∫ĝ²|W|`. Reason (after the run): `e^{−iτL}/(½ − iτ) = ∫_{−L}^{∞} e^{−(v+L)/2} e^{iτv} dv`, the transform of a
   decaying exponential starting at `−L`, which overlaps the windows' range `[−L, L]`; the form "supported beyond `L`" holds
   only on `Re s > 1` (the growing `e^{u/2}` on `u ≥ L`) and does not continue to the line as a kernel. So adding `W` changes
   the Weil form on windows: it is not a completion in the sense of `WeilMagicP` (frequencies beyond `log x`).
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

So the completion `riemannHypothesis_of_grass_completions` needs must come from frequencies beyond `log x` proper (the
certificates' cosines), not from the Ward factor; the Ward factor's role stays the mean-square convergence of
`2026-11-14_ward_sections`, which is a different statement.
