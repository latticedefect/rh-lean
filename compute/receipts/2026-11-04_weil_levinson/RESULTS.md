# weil_levinson — results (run 2026-11-04/05, written up 2026-11-13 from the stored files)

VERDICT: NEG for K (the canary as registered: the entropy rate never falls e² below ζ's before a control loses positivity); P: ζ's form is positive on the span up to x = 54.6, the top of the range (sign confirmed by `eigvalsh` to x = 54.6 at δ = 0.1 and to x = 17.3 at δ = 0.05)

## Validation
* V1 (the kernel is Weil's): max |T(m) − 2 Σ_γ φ̂(γ)² cos(mδγ)| / T(0) over 10000 zeros = 4.07·10⁻⁹ (δ = 0.05), 2.26·10⁻⁹
  (δ = 0.1); bound 10⁻⁸. PASS.
* V2, sign (evaluated at the write-up, see RUN.md): Levinson's positivity agrees with `eigvalsh` at every lag where
  `|λ_min| > 10⁻¹² T(0)`: ζ at δ = 0.05, 54 of 77 lags (x ≤ 17.29; above it `λ_min/T(0)` is `9·10⁻¹³ … 5·10⁻¹⁴`, below the floor);
  ζ at δ = 0.1, all 37 lags (`λ_min/T(0) ≥ 1.46·10⁻¹¹`); every lag of C1, C2, C3 at both δ. No disagreement. PASS where defined.
* V2, log det (evaluated at the write-up): `|log det T_N − Σ log E_k|` relative is within the registered 10⁻⁸ for ζ up to
  x = 8.58 (δ = 0.05, k ≤ 39) and up to x = 33.1 (δ = 0.1, k ≤ 31); above that it is `1.2·10⁻⁸ … 5.9·10⁻⁸` up to x = 17.3 and
  `7·10⁻⁷` at x = 54.6 (δ = 0.05), `1.0 … 1.2·10⁻⁸` at x = 36.6, 44.7, 49.4 (δ = 0.1). For the controls it is `≤ 7·10⁻¹⁰`. So ζ's
  prediction errors are validated to the registered tolerance only up to x = 8.58 (δ = 0.05) and x = 33.1 (δ = 0.1).
* V3 (the controls fail where the record says): C1 first has `E_k ≤ 0` at x = 2.586 (δ = 0.05), 2.718 (δ = 0.1), inside [2, 4]; C2
  at x = 5.474 (both δ), inside [5, 7.5]; ζ keeps `E_k > 0` to x = 54.6. PASS.

## P (positivity of ζ's form on the span)
`E_k > 10⁻¹² T(0)` at every lag up to x = 54.6 at both δ (the last level computed): `E_k/T(0) = 1.23·10⁻⁵` (δ = 0.05),
`2.11·10⁻⁶` (δ = 0.1) there. A float64 number on this span, not a proof; validated as stated under V2.

## K (the canary)
`k*` = first lag with `E_k ≤ 0`; `k_c` = first lag before it with `e_k(control) − e_k(ζ) ≤ −2`.

| δ | control | k* | x* | k_c | e_k(control) − e_k(ζ) at k* − 3, k* − 2, k* − 1 | γ_k* (control) | γ_k* (ζ) |
|---|---|---|---|---|---|---|---|
| 0.05 | C1 (comb × 1.01) | 15 | 2.586 | none | −0.0019, −0.0246, −0.3116 | 1.495 | 0.556 |
| 0.05 | C2 (primes 2, 3 only) | 30 | 5.474 | none | 0, 0, +0.0122 | −76.2 | 0.649 |
| 0.1 | C1 | 6 | 2.718 | none | −0.0000, −0.0001, −0.0331 | 1.106 | 0.842 |
| 0.1 | C2 | 13 | 5.474 | none | 0, 0, 0 | −3.58 | −0.087 |

NEG by the registered rule: at no lag before a crossing is the control's entropy rate e² below ζ's; the largest fall is 0.31, one
lag before C1's crossing at δ = 0.05.

C3 (comb × 0.99, reported only): `E_k ≤ 0` first at x = 2.858 (δ = 0.05, k = 17, γ = −3.64) and x = 3.004 (δ = 0.1, k = 7,
γ = −1.55); its entropy rate is above ζ's before the crossing (+0.57, +0.49 at the two lags before, δ = 0.05).

## ζ's entropy rate and reflection coefficients (reported)
`e_k = log(E_k/T(0))` at x = 2, 3, 5, 7.39, 10, 20, 55: −1.16, −4.32, −8.16, −9.60, −9.86, −10.42, −11.31 (δ = 0.05);
−0.93, −7.22, −9.08, −9.29, −9.95, −10.94, −13.07 (δ = 0.1). Fitted slope per unit `L = log x`: −7.17 (δ = 0.05), −7.02 (δ = 0.1) on
`2 ≤ x ≤ 7.39`; −0.79 (δ = 0.05), −2.01 (δ = 0.1) on `7.39 ≤ x ≤ 55`. The two δ agree on the early slope and not on the late one.
`λ_min/T(0)` of ζ's leading blocks: `2·10⁻³` at x = 2.2, `9·10⁻⁷` at 3.0, `5·10⁻¹⁰` at 4.1, `5·10⁻¹¹` at 5.5, `5·10⁻¹⁴` at 54.6
(δ = 0.05), while `E_k/T(0)` is `1.6·10⁻⁴` at 5.5 and `1.2·10⁻⁵` at 54.6. Largest `|γ_k|` of ζ: 0.813 at x = 3.32 (δ = 0.05), 0.971 at
x = 3.00 (δ = 0.1); no `|γ_k| > 0.9` at δ = 0.05, one at δ = 0.1.

## Reading of the stored data (post hoc, not registered)
1. **The canary had no room, by the design of the controls.** A prime power `n` enters `T(m)` only at lags `m > log n/δ − 4`
   (the order-8 B-spline has support `|·| < 4`), and each control equals ζ until its changed term enters.
   * C2 (prime 5 removed): equal to ζ through lag 28 (δ = 0.05) and lag 12 (δ = 0.1); first differs at lag 29 and 13; `E_k ≤ 0`
     at lag 30 and 13. With prime 5's term missing the form is negative at the first or second lag at which the window sees `log 5`.
   * C1 (× 1.01): prime 2 enters at lag 10 (δ = 0.05) and 3 (δ = 0.1); `E_k ≤ 0` at lag 15 and 6. C3 (× 0.99): at lag 17 and 7.
   So no lead of five lags was possible for C2, and the test measured how fast positivity is lost after a prime's term is changed
   (zero to seven lags, at most 0.4 in `log x`), in both directions of the change.
2. **Levinson's step is an interval for the next lag.** In the recursion `γ_k = −(T(k) − T̂(k))/E_{k−1}` with
   `T̂(k) = −Σ_j a_j T(k − j)` the value predicted from the lags below, so `|γ_k| < 1 ⟺ |T(k) − T̂(k)| < E_{k−1}`: the positive
   block of size `k` extends to size `k + 1` exactly when the new lag lies within `E_{k−1}` of its prediction. At δ = 0.05, lag 30,
   `E_29/T(0) = 2.8·10⁻⁴` and removing prime 5's term moves `T(30)` by 76 times that half-width (`γ = −76.2`); ζ's own value sits
   at 0.65 of it. The term of each new prime is fixed by the lags below it to within `E_{k−1}`, and `E_{k−1}/T(0)` is between `7·10⁻⁵` and
   `2·10⁻⁶` from x = 9 on.
3. **Which parity sector fails.** A Toeplitz block commutes with the reflection of its translates, so its eigenvectors are even or
   odd about the centre of the interval; with `f`, `b` the forward and backward residuals, `‖f ± b‖² = 2E_{k−1}(1 ∓ γ_k)`, so
   `γ_k > 1` is a negative even direction and `γ_k < −1` a negative odd one. Computed at the write-up from the stored `t` (the
   eigenvector of the first negative eigenvalue, and the smallest eigenvalue of each sector, over `T(0)`):

   | δ | control | γ at the crossing | negative direction | even-sector minimum | odd-sector minimum |
   |---|---|---|---|---|---|
   | 0.05 | C1 (comb × 1.01) | 1.495 | even | −6.6·10⁻⁵ | +1.3·10⁻² |
   | 0.05 | C2 (prime 5 removed) | −76.2 | odd | +1.3·10⁻¹⁰ | −3.6·10⁻⁴ |
   | 0.05 | C3 (comb × 0.99) | −3.64 | odd | +2.1·10⁻⁴ | −2.3·10⁻³ |
   | 0.1 | C1 | 1.106 | even | −1.3·10⁻⁴ | +3.8·10⁻² |
   | 0.1 | C2 | −3.58 | odd | +5.8·10⁻⁸ | −6.6·10⁻⁶ |
   | 0.1 | C3 | −1.55 | odd | +6.4·10⁻⁴ | −2.6·10⁻³ |

   Too much prime weight is lost in the even sector; too little, or a missing prime, in the odd sector, each time with the other
   sector still positive. For ζ both sectors are positive at every level computed and the even minimum is the smaller: over `T(0)`,
   even `8·10⁻⁵`, odd `1·10⁻²` at x = 2.59; `2·10⁻¹¹`, `3·10⁻¹⁰` at 7.03; `5·10⁻¹⁴`, `7·10⁻¹³` at 54.6 (δ = 0.05; the last two
   are at the float floor).

## Not established
Positivity beyond this span, δ and x ≤ 55; ζ's prediction errors to the registered tolerance above x = 8.58 (δ = 0.05) and 33.1
(δ = 0.1); the late slope of ζ's entropy rate (the two δ disagree); anything about a canary with a threshold other than the
registered one or with controls that differ from ζ over more lags.
