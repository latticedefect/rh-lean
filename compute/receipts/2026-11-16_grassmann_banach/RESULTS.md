# grassmann_banach — results

**VERDICT: NEG** (H1 NEG, H2 NEG, H2′ NEG; C1–C4 PASS).

Controls (`J = 9`, every level): C1 Plancherel `≤ 3.3·10⁻¹⁴`; C2 `A(0) = Gram` `≤ 1.0·10⁻¹³`; C4 cutoff `≤ 1.9·10⁻¹⁴`;
C3 the target `W_n` is nonnegative on photon-free `(n+1)`-windows, least values `6.8·10⁻³, 2.6·10⁻⁶, 2.1·10⁻⁸, 3.5·10⁻⁹,
4.0·10⁻¹⁰, 1.7·10⁻¹⁰, 5.5·10⁻¹²` at `n = 2 … 8`.

1. **hpos fails at every level `n ≥ 3`, already at `k = 0` (H1).** `Q_0` is the determinant over no primes: the archimedean term
   alone, the same for every order. Least value `λ_k(n)` of `Q_k` per unit `L²` norm on photon-free `(n+1)`-windows, increasing order:

   | `n` | primes | `λ_0` | `λ_1` | `λ_2` | `λ_3` | `λ_{π(n)} = W_n` |
   |---|---|---|---|---|---|---|
   | 2 | 2 | 0.1525 | | | | 0.0068 |
   | 3 | 2, 3 | −0.0837 | −0.0180 | | | 2.6e−6 |
   | 4 | 2, 3 | −0.2365 | −0.2448 | | | 2.1e−8 |
   | 5 | 2, 3, 5 | −0.3474 | −0.4047 | 3.5e−9 | | 3.5e−9 |
   | 6 | 2, 3, 5 | −0.4335 | −0.4238 | −0.1376 | | 4.0e−10 |
   | 7 | 2, 3, 5, 7 | −0.5033 | −0.4282 | −0.3060 | 1.7e−10 | 1.7e−10 |
   | 8 | 2, 3, 5, 7 | −0.5617 | −0.4640 | −0.3306 | −0.0087 | 5.5e−12 |

   (At `n = 5, 7` the least value of `Q_{π(n)−1}` equals that of `W_n`; the forms differ, their minima agree to the digits shown.) The archimedean term is not
   positive on these windows: the primes are what make the form nonnegative, so a partial determinant is negative. The order cannot
   fix `k = 0`, and every order is negative somewhere (`data/results.json`, `orders`). `J = 6` gives the same signs.
2. **The contraction fails for every order (H2, H2′).** At every `n ≥ 3` and `k < π(n)` the error `E_k = Q_k − W_n` is an indefinite
   form on photon-free windows, so it vanishes on a cone of windows where `E_{k+1}` does not: for instance at `n = 4`, `k = 0`, a window
   with `E_0 = 0` and `E_1 = −0.091`, so no `κ < 1` exists for it. Witnesses are in `data/results.json` (`witness_coeffs` in the basis
   `b(w/a)P_{2j}(w/a)`).
3. **What survives: `n = 2`.** There `Q_0 ≥ 0.15` and `Q_1 = W_2`, so the one-prime approximant meets both hypotheses at the one
   level that is already sealed (`≤ 7/2`).

Reach: the door needs a nonnegative sequence converging to `W_n`; adding the primes one local factor at a time is not one, at any
level above 2 and in any order. The Banach doors stay equivalent to `widen_core` with nothing gained from the determinant.
