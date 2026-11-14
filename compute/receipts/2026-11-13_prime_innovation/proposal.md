# prime_innovation — proposal (registered 2026-11-13, before any computation)

Tom: "yeah I've been saying that the margins adn the how it grows/shrinsk is shere the rh is hiding", "Okay what's next does it tell
us something", "Go for the gusto" (to: a fine-resolution run of what each prime's entry does to the margin). Hints H97 (the entropy
canary, Levinson), H29 ("where it carries across primes", not yet recorded), H30 ("they come together and proof it collectively with
convergence"). Context: `compute/receipts/2026-11-04_weil_levinson` (float64, spacing 0.05 and 0.1; written up today);
`intake/raw/plans_2026-11-13/levinson_step/` (`RH.CrossPairing.weilSB_of_disjoint_kernel`, `RH.LevinsonStep.statPos_iff_cross`).

## The question
In Levinson's recursion on translates of one bump, the margin is `E_k = E_{k−1}(1 − γ_k²)` and positivity is `|γ_k| < 1`. The lags
below an integer `n` do not contain `n`'s term. So they fix an interval of weights `(c_n⁻, c_n⁺)` that a point mass at lag `log n`
may carry with the form staying positive through `n`'s entry. Under RH the true weight (`Λ(n) n^{−1/2}`, `0` if `n` is not a
prime power) is inside. The run measures, for every integer `n ≤ 24`: the interval, its centre `ĉ_n` (the weight the lower lags
predict), its half-width `h_n` (how sharply `n` is pinned), where the true weight sits in it, and which parity sector closes each
end. Bold form of the claim: **the form below `n` predicts whether `n` is a prime power and its weight, and the prediction
sharpens with `n`.**

## Objects (fixed before the run)
* Bump `φ(w) = B_4(w/δ)` (centred cubic B-spline), translates at spacing `δ`; `A(t) = ∫ φ(w) φ(w + t) dw = δ B_8(t/δ)`.
* Toeplitz column, evaluated in lag space (no frequency integral):
  `T(m) = ½ k(0) S_m(0) + ½ ∫₀^∞ w(y)(S_m(0) − S_m(y)) dy + ∫₀^∞ 2cosh(y/2) S_m(y) dy − Σ_n Λ(n) n^{−1/2} S_m(log n)`,
  `S_m(y) = A(y − mδ) + A(y + mδ)`, `w(y) = 2e^{−y/2}/(1 − e^{−2y})`, `k(0) = ψ(¼) − log π`. For `m ≥ 8` this is
  `∫ (e^{y/2} − e^{−5y/2}/(1 − e^{−2y})) A(y − mδ) dy − Σ_n Λ(n) n^{−1/2} A(log n − mδ)` (the kernel form, Lean).
* Levinson–Durbin in mpmath: `γ_k`, `E_k`; `x_k = exp((k + 4)δ)`.
* Block of an integer `n`: the lags `k` with `|kδ − log n| < 4δ`. Trial weight `c` at `n`: `T_c(k) = T(k) − (c − c_n) A(kδ − log n)`
  on the block, the recursion restarted from the state just below the block; `c` is admissible if every `E_k` of the block is
  `> 0`. `c_n⁺ = sup`, `c_n⁻ = inf` of the admissible `c` (an interval: the admissible set is convex), by decade search and
  bisection to relative `10⁻⁸`. `ĉ_n = (c_n⁺ + c_n⁻)/2`, `h_n = (c_n⁺ − c_n⁻)/2`, `p_n = (c_n − ĉ_n)/h_n`.
* Sector at an end: at the first inadmissible `c` beyond it, the sign of `γ` at the first lag with `E ≤ 0`: `γ > 1` even, `γ < −1`
  odd (`‖f ± b‖² = 2E(1 ∓ γ)`).
* Grid: `δ = 0.004` (primary; integers `2 ≤ n ≤ 24`, lags to `log 25`), `δ = 0.008` (check; `2 ≤ n ≤ 12`), `δ = 0.05`
  (comparison with the stored run only). Non-integer positions `2.5, 3.5, 6.5, 10.5` (true weight 0) as an internal control.
  `dps = 150`; a rerun of `δ = 0.008` at `dps = 300`.

## Disclosure
Seen before this registration: all of `weil_levinson` (its `γ_k`, `E_k` in float64; `γ ≤ 0.6` past `x = 5.5` at `δ = 0.05`; the
controls: prime 5 removed moves `T(30)` by 76 half-widths, i.e. `h ≈ 2.5·10⁻⁴` against `c₅ = 0.72` at `δ = 0.05`); the record's
`prime_weight` (`λ ∈ (0.99856, 1 + 1.3·10⁻⁶)` at `x = 2.99`, all primes scaled together, even photon-free windows), `edge_scan`
(width `≈ 10⁻¹⁰` from `x = 4.5`), `parity_gap` (even₀ < odd₀, ratio to 2000). Nothing has been computed in high precision or at a
spacing below `0.05`, and no per-integer interval has been computed.

## HYPOTHESES
H1 (the float picture is real): at `δ = 0.05` the high-precision `γ_k` equal the stored float64 ones within `10⁻³` for `x_k ≤ 8.58`
and within `0.05` for every `k ≤ 76`.
H2 (prediction): for every integer `3 ≤ n ≤ 24` at `δ = 0.004`, and `3 ≤ n ≤ 12` at `δ = 0.008`, `h_n ≤ 10⁻² · max(c_n, n^{−1/2})`:
the lower lags fix the weight at `n` to one percent of the natural size, prime power or not; and at the four non-integer positions
`|ĉ| ≤ h` with the same bound on `h`.
H3 (sectors): the upper end `c_n⁺` is closed by the even sector and the lower end `c_n⁻` by the odd sector, for at least 80% of the
integers at each spacing.
H4 (sharpening; reported with a rule): `log₁₀ h_n` against `n`, least squares on `5 ≤ n ≤ 24` at `δ = 0.004`, has negative slope
(the pinning sharpens with `n`).

## WHAT WOULD REFUTE
H1: some `|γ_hp − γ_f64| > 0.2` at `k ≤ 76` (then the float values past the validated range were artefacts).
H2: `h_n > 10⁻¹ · max(c_n, n^{−1/2})` for some `n ≥ 5` at `δ = 0.004` (the lower lags do not pin the weight), or the true weight
outside `(c_n⁻, c_n⁺)` (that would be a negative direction of ζ's form on the span: a method error unless reproduced at
`dps = 300`).
H3: fewer than 50% of the integers with (upper: even, lower: odd).
H4: slope `≥ 0`.

## Verdict rule
Each of H1–H4 positive if its HYPOTHESIS holds, negative if its refutation holds, inconclusive otherwise; a failed control makes
the parts that use it inconclusive. Reported without a rule: `p_n` (where the true weight sits), the margin kept across each
block `∏(1 − γ_k²)`, `max |γ_k|` per block, the share of the total log-margin lost inside blocks, the same at `δ = 0.008`
against `δ = 0.004` (what depends on the spacing).

## Controls
* C1 (the evaluator): at `δ = 0.05` and `0.1`, the lag-space column equals the stored frequency-space column `t` of
  `weil_levinson` (validated there against 10000 zeros to `4·10⁻⁹`) within `10⁻⁷ · T(0)` at every stored lag.
* C2 (the old controls): at `δ = 0.05` the comb × 1.01 first has `E_k ≤ 0` at `k = 15`, primes {2, 3} only at `k = 30`, the comb
  × 0.99 at `k = 17`, with `γ` at the crossing `> 1`, `< −1`, `< −1`.
* C3 (precision): `δ = 0.008` at `dps = 300` against `dps = 150`: every `γ_k` within `10⁻³⁰`, every `h_n` within `10⁻⁶` relative.
* C4 (the bisection): for `n = 5` at `δ = 0.05` (block lags 29–35), `h` is within a factor 3 of the old run's `E_29/A(0) ≈ 2.5·10⁻⁴`.

## NODES
None in the DAG. Context: `RH_Stitch_TransferStep_weilForm_succ_eq`; intake `RH.CrossPairing.weilSB_of_disjoint_kernel`,
`RH.LevinsonStep.statPos_iff_cross`, `RH.LevinsonEquiv.rh_iff_statPos`.

Script: `compute/sage/prime_innovation/prime_innovation.py`, written after this proposal is committed. Cap 60 min.
